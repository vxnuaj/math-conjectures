import SmallCaps.SliceWalk

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

theorem plain_block (s : Finset (Fin n)) (x : Cube n) :
    plain s x = block s (fun _ => 1) x := by simp [plain,block,sg]

theorem prob_one (ho : Odd s.card) : prob s 1 1 = u (s.card+2) := by
  unfold prob slab
  simp only [one_mul,plain_block]
  rw [block_law s _ (fun t => if t = 1 then 1 else 0)]
  obtain ⟨l,h⟩ := ho
  rw [h,← Switch.weight_center,bin]
  have he (j : ℕ) : (2*(j:ℝ)-↑(2*l+1:ℕ) = 1) ↔ j=l+1 := by
    push_cast
    rw [← Nat.cast_inj (R:=ℝ)]
    push_cast
    constructor <;> intro h' <;> linarith
  simp only [he,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos
    (mem_range.mpr (show l+1 < 2*l+1+1 by omega)),Switch.weight,add_zero]

theorem plain_steps (ho : Odd s.card) (x : Cube n) :
    ∃ e : ℝ, |e|=1 ∧ ∃ l : ℕ, e*plain s x=e+2*l := by
  rw [plain_block]
  obtain ⟨l,h⟩ := block_parity s (fun _ => 1) x
  obtain ⟨j,hj⟩ := ho
  rw [h,hj]
  push_cast
  rcases le_or_gt l j with hl|hl
  · exact ⟨-1,by norm_num,j-l+1,by rw [Nat.cast_add,Nat.cast_sub hl]; push_cast; ring⟩
  exact ⟨1,abs_one,l-(j+1),by rw [Nat.cast_sub hl]; push_cast; ring⟩

theorem all_slabs (s : Finset (Fin n)) (f : Cube n → ℝ) :
    (∑ q ∈ univ.image (plain s), slab s 1 q f) = E f := by
  unfold slab E
  rw [← sum_div,sum_comm]
  simp only [one_mul,sum_ite_eq,if_pos (mem_image_of_mem _ (mem_univ _))]

theorem cauchy_slab (hd : ∑ i ∈ s, d i = 0) (ho : Odd s.card) (ht : 0 ≤ t)
    (hs : 1 < s.card) (hL : L ≤ s.card) (hL' : 0 < L)
    (hc : 0 ≤ c) (hc' : c*(s.card+1) ≤ s.card-L) (x : Cube n) :
    c*slab s 1 1 (test s d t)*slab s 1 (plain s x) (fun z => 1-plain s z^2/L^2) ≤
      prob s 1 1*slab s 1 (plain s x) (test s d (c*t)) := by
  have h₀ := mul_nonneg hc (slab_nn s 1 1 d t)
  by_cases h : |plain s x| ≤ L
  · obtain ⟨e,he,l,hl⟩ := plain_steps ho x
    have hp : e*plain s x ≤ L := (le_abs_self _).trans (by rwa [abs_mul,he,one_mul])
    have hh := test_band hd he ht hs hL hp ⟨l,hl⟩ hc hc'
    have heq (g : Cube n → ℝ) :
        slab s e (e*plain s x) g = slab s 1 (plain s x) g := by
      have hp := abs_pos.mp (show 0 < |e| by rw [he]; norm_num)
      simp [slab,hp]
    rw [prob,heq,heq] at hh
    exact le_trans (mul_le_mul_of_nonneg_left
      (slab_mono fun _ _ => sub_le_self _ (by positivity)) h₀) hh
  have hn : slab s 1 (plain s x) (fun z => 1-plain s z^2/L^2) ≤ 0 := by
    have hz : slab s 1 (plain s x) (fun _ => 0) = 0 := by simp [slab,E]
    rw [← hz]
    apply slab_mono
    intro z hz'
    rw [one_mul] at hz'
    rw [hz',sub_nonpos,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_left₀ hL'.le (lt_of_not_ge h).le 2).trans_eq (sq_abs _)
  exact (mul_nonpos_of_nonneg_of_nonpos h₀ hn).trans
    (mul_nonneg (prob_nn _ _ _) (slab_nn _ _ _ _ _))

/-- Comparison with an unconditional cube, losing only the fraction outside
the central band and the deterministic contraction of the head. -/
theorem transfer (hd : ∑ i ∈ s, d i = 0) (ho : Odd s.card) (ht : 0 ≤ t)
    (hs : 1 < s.card) (hL : L ≤ s.card) (hL' : 0 < L)
    (hc : 0 ≤ c) (hc' : c*(s.card+1) ≤ s.card-L) :
    c*(1-s.card/L^2)*slab s 1 1 (test s d t) ≤ u (s.card+2)*E (test s d (c*t)) := by
  have h (q : ℝ) (hq : q ∈ univ.image (plain s)) :
      c*slab s 1 1 (test s d t)*slab s 1 q (fun z => 1-plain s z^2/L^2) ≤
        prob s 1 1*slab s 1 q (test s d (c*t)) := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hq
    exact cauchy_slab hd ho ht hs hL hL' hc hc' x
  have hu := sum_le_sum h
  have hh : E (fun z => plain s z^2/L^2) = (s.card:ℝ)/L^2 := by
    simp only [div_eq_mul_inv,mul_comm _ (L^2)⁻¹,E_mul,plain,walk_square]
  rw [← mul_sum,← mul_sum,all_slabs,all_slabs,prob_one ho,E_sub,E_const,hh] at hu
  linarith only [hu]

end SmallCaps.Slice

