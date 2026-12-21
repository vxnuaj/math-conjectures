import SmallCaps.SliceCall

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

open Switch

def slopeMean (s : Finset (Fin n)) (d : Vec n) := (∑ i ∈ s, d i)/s.card
def demean (s : Finset (Fin n)) (d : Vec n) (i : Fin n) :=
  d i - if i ∈ s then slopeMean s d else 0

theorem decomposition (hs : 0 < s.card) (d : Vec n) :
    (s.card:ℝ)*slopeMean s d = ∑ i ∈ s, d i := by
  unfold slopeMean
  field_simp

theorem demean_sum (hs : 0 < s.card) (d : Vec n) : ∑ i ∈ s, demean s d i = 0 := by
  simp only [demean,sum_sub_distrib,sum_ite_mem,inter_self,sum_const,nsmul_eq_mul,
    decomposition hs d,sub_self]

theorem demean_norm (hs : 0 < s.card) (d : Vec n) :
    normSq (demean s d) + s.card*slopeMean s d^2 = normSq d := by
  unfold normSq demean
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_ite,mul_zero,ite_pow,
    zero_pow (by decide : 2 ≠ 0),sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,← sum_mul,
    ← mul_sum]
  linarith only [congrArg (fun z => z*slopeMean s d) (decomposition hs d)]

theorem demean_lin (s : Finset (Fin n)) (d : Vec n) (x : Cube n) :
    lin (demean s d) x = lin d x-slopeMean s d*plain s x := by
  simp [lin,demean,sub_mul,sum_sub_distrib,ite_mul,plain,mul_sum]

def contraction (t : ℝ) := 1-2/t^4

theorem contraction_pos (ht : 8 ≤ t) : 3/4 ≤ contraction t := by
  have hp : 0 < t := by linarith
  rw [contraction,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (by norm_num) ht 4]

theorem contraction_window (ht : 8 ≤ t) (hk : t^12 ≤ (k:ℝ)) :
    let c := contraction t
    let L := k/t^4
    L ≤ k ∧ 0 < L ∧ c*(k+1) ≤ k-L ∧ c ≤ 1-k/L^2 ∧ 263/60 ≤ c*(c*t) := by
  have hp : 0 < t := by linarith
  have hk' := (pow_pos hp 12).trans_le hk
  have hr : 1 ≤ t := by linarith
  have hh : t^4 ≤ (k:ℝ) := (pow_le_pow_right₀ hr (by decide : 4 ≤ 12)).trans hk
  have h₀ := contraction_pos ht
  refine ⟨div_le_self hk'.le (one_le_pow₀ hr),by positivity,?_,?_,?_⟩
  · unfold contraction
    field_simp
    linarith only [hh]
  · unfold contraction
    field_simp
    linarith only [hk,hk']
  have hx : (3/4:ℝ)*(3/4*8) ≤ contraction t*(contraction t*t) := by gcongr
  exact le_trans (by norm_num) hx

theorem near_center (ho : Odd s.card) (ht : 8 ≤ t) (hk : t^12 ≤ (s.card:ℝ))
    (hu : normSq d ≤ 1) :
    contraction t^2*(2*slab s 1 1 (forward d t)) ≤
      u (s.card+2)*premium (contraction t*(contraction t*t)) := by
  have hp : 0 < t := by linarith
  have hs : 1 < s.card := by
    have hr : 1 < (s.card:ℝ) := (by linarith only [pow_le_pow_left₀ (by norm_num) ht 12] : (1:ℝ) < t^12).trans_le hk
    exact_mod_cast hr
  have h := (demean_norm ho.pos d).le.trans hu
  have hn : 0 ≤ normSq (demean s d) := by unfold normSq; positivity
  have hx : normSq (demean s d) ≤ 1 := by
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (sq_nonneg (slopeMean s d))]
  have hm : slopeMean s d ≤ 2/t^3 := by
    have h₁ : t^6 ≤ (s.card:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 6 ≤ 12)).trans hk
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,le_div_iff₀ (by positivity)]
    linarith only [h,hn,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (slopeMean s d))]
  have ha : slab s 1 1 (forward d t) ≤
      slab s 1 1 (forward (demean s d) (contraction t*t)) := by
    apply slab_mono
    intro x hh
    rw [one_mul] at hh
    rw [forward,forward,demean_lin,hh]
    apply max_le_max _ le_rfl
    rw [show contraction t*t=t-2/t^3 by unfold contraction; field_simp]
    linarith only [hm]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := contraction_window ht hk
  have hc := (by norm_num : (0:ℝ)≤3/4).trans (contraction_pos ht)
  have hnn : 0 ≤ slab s 1 1 (forward d t) :=
    by rw [show slab s 1 1 (forward d t)=slab s 1 1 (test s d t)/2 by
        rw [slab_pair];ring]
       exact div_nonneg (slab_nn _ _ _ _ _) (by norm_num)
  apply le_trans _ (central_call (demean_sum ho.pos d) ho (by positivity) hs h₁ h₂ hc h₃ h₅ hx)
  rw [sq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₄ hc)
    (mul_le_mul_of_nonneg_left ha (by norm_num)) (by positivity) (mul_nonneg hc (hc.trans h₄))

end SmallCaps.Slice

