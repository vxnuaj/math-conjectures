import SmallCaps.SliceHinge

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

theorem test_nn (s : Finset (Fin n)) (d : Vec n) (t : ℝ) (x : Cube n) :
    0 ≤ test s d t x := le_max_right _ _

theorem slab_nn (s : Finset (Fin n)) (e q : ℝ) (d : Vec n) (t : ℝ) :
    0 ≤ slab s e q (test s d t) := by
  unfold slab E
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro x _
  split
  · exact test_nn _ _ _ _
  exact le_rfl

theorem test_mono (s : Finset (Fin n)) (d : Vec n) (ht : t ≤ v) (x : Cube n) :
    test s d v x ≤ test s d t x := by
  unfold test
  rw [hinge_eq,hinge_eq]
  gcongr

theorem test_next (hd : ∑ i ∈ s, d i = 0) (he : |e|=1)
    (hq : q+2 ≤ s.card) (t : ℝ) :
    (s.card-(q+2))*slab s e q (test s d ((s.card-q)*t)) ≤
      (s.card+(q+2))*slab s e (q+2) (test s d ((s.card-(q+2))*t)) := by
  let c := (s.card-q-2)/(s.card-q)
  have hp : 0 < s.card-q := by linarith only [hq]
  have hc : 0 ≤ c := div_nonneg (by linarith only [hq]) hp.le
  have hc' : c ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hw : (s.card-q)*c = s.card-q-2 := by unfold c; field_simp
  rw [← edge_sum he,← slab_smul]
  apply slab_mono
  intro x hx
  have ha := test_average hd he x hc hc' (by rw [hx,hw]) ((s.card-q)*t)
  rw [hx,← mul_assoc c,mul_comm c,hw,sub_sub] at ha
  exact ha

theorem test_steps (hd : ∑ i ∈ s, d i = 0) (he : |e|=1) (t : ℝ) (l : ℕ)
    (hq : e+2*l ≤ s.card) :
    let q := e+2*(l:ℝ)
    (s.card-q)*prob s e q*slab s e e (test s d ((s.card-e)*t)) ≤
      (s.card-e)*prob s e e*slab s e q (test s d ((s.card-q)*t)) := by
  induction l with
  | zero => simp only [Nat.cast_zero,mul_zero,add_zero,le_refl]
  | succ l ih =>
    let q := e+2*(l:ℝ)
    have hs : e+2*(l.succ:ℝ) = q+2 := by unfold q; push_cast; ring
    rw [hs] at hq
    simp only [hs]
    have h₀ : -1 ≤ e := (abs_le.mp he.le).1
    have h₁ : 0 ≤ (s.card:ℝ)-e := by
      unfold q at hq
      linarith only [hq,Nat.cast_nonneg l (α:=ℝ)]
    have h₂ : 0 < (s.card:ℝ)+(q+2) := by
      unfold q
      linarith only [h₀,Nat.cast_nonneg l (α:=ℝ),Nat.cast_nonneg s.card (α:=ℝ)]
    apply le_of_mul_le_mul_left _ h₂
    have h₃ := mul_le_mul_of_nonneg_left (test_next hd he hq t)
      (mul_nonneg h₁ (prob_nn s e e))
    have h₄ := mul_le_mul_of_nonneg_left (ih (by unfold q at hq; linarith only [hq]))
      (sub_nonneg.mpr hq)
    have h₅ := congrArg (fun z => (s.card-(q+2))*z*slab s e e (test s d ((s.card-e)*t)))
      (prob_next he s q)
    unfold q at *
    linarith only [h₃,h₄,h₅]

theorem test_band (hd : ∑ i ∈ s, d i = 0) (he : |e|=1) (ht : 0 ≤ t)
    (hs : 1 < s.card) (hL : L ≤ s.card) (hp : q ≤ L)
    (hn : ∃ l : ℕ, q=e+2*l) (hc : 0 ≤ c) (hc' : c*(s.card+1) ≤ s.card-L) :
    c*slab s 1 1 (test s d t) * prob s e q ≤
      prob s 1 1*slab s e q (test s d (c*t)) := by
  have h₀ : e ≤ 1 := (abs_le.mp he.le).2
  have h₁ : -1 ≤ e := (abs_le.mp he.le).1
  have hk : (1:ℝ) < s.card := by exact_mod_cast hs
  have he' : 0 < s.card-e := by linarith
  have h₂ : c*(s.card-e) ≤ s.card-q := by
    linarith only [hc',hp,mul_le_mul_of_nonneg_left h₁ hc]
  have h₃ : c*t ≤ (s.card-q)*(t/(s.card-e)) := by
    rw [← mul_div_assoc,le_div_iff₀ he']
    linarith only [mul_le_mul_of_nonneg_right h₂ ht]
  have h₄ : prob s e e = prob s 1 1 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp he with h|h <;>
      simp [prob,slab,h]
  have h₅ : slab s e e (test s d t) = slab s 1 1 (test s d t) := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp he with h|h <;>
      simp [slab,h]
  obtain ⟨l,hl⟩ := hn
  have h := test_steps hd he (t/(s.card-e)) l (by rw [← hl]; exact hp.trans hL)
  dsimp only at h
  rw [← hl,mul_div_cancel₀ _ he'.ne',h₄,h₅] at h
  have hu := slab_mono (s:=s) (q:=q) (e:=e) fun x _ => test_mono s d h₃ x
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (prob_nn s e q))
    (slab_nn s 1 1 d t)).trans (h.trans (mul_le_mul_of_nonneg_left hu
      (mul_nonneg he'.le (prob_nn s 1 1))))
  apply le_of_mul_le_mul_left _ he'
  linarith only [hh]

end SmallCaps.Slice

