import MeanAtom
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits
variable {ι : Type} [Fintype ι] {k : ℕ} {u : ι → ℝ} {c L : ℝ}

def tilt (u : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  if u i = 0 then 1 else s / (s+(1-s)*u i)

theorem vanish {a b : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (pos : 0 < L)
    (h : ∀ x : ℝ, 0 < x → L*x^a ≤ x^b*f x) : b ≤ a := by
  by_contra! lt
  let g := fun x : ℝ => x^(b-a)*f x
  have m : Continuous g := by unfold g; fun_prop
  have w : L ≤ g 0 := by
    apply ContinuousWithinAt.closure_le (s := Set.Ioi (0:ℝ))
      (by rw [closure_Ioi]; exact Set.self_mem_Ici)
      continuousWithinAt_const m.continuousWithinAt
    intro x hx
    change 0 < x at hx
    apply le_of_mul_le_mul_right _ (pow_pos hx a)
    rw [show g x*x^a = x^b*f x by
      unfold g; rw [mul_right_comm,← pow_add,Nat.sub_add_cancel lt.le]]
    exact h x hx
  rw [show g 0 = 0 by simp [g,zero_pow (Nat.sub_pos_of_lt lt).ne']] at w
  exact pos.not_ge w

theorem capDegrees (pos : 0 < L) (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ c*∏ i, (x+u i)) :
    (univ.filter fun i => u i = 0).card ≤ k ∧ k ≤ Fintype.card ι := by
  constructor
  · apply vanish (f := fun x => c*∏ i with ¬u i = 0, (x+u i)) (by fun_prop) pos
    intro x hx
    have t := cap x hx
    rw [← prod_filter_mul_prod_filter_not univ (fun i => u i = 0)] at t
    have h : (∏ i with u i = 0, (x+u i)) =
        x^(univ.filter fun i => u i = 0).card := by
      rw [← prod_const]
      exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,add_zero]
    rw [h,mul_left_comm] at t
    exact t
  · apply vanish (f := fun x => c*∏ i, (1+x*u i)) (by fun_prop) pos
    intro x hx
    have t := mul_le_mul_of_nonneg_left (cap x⁻¹ (by positivity))
      (pow_nonneg hx.le (Fintype.card ι) : 0 ≤ x^(Fintype.card ι))
    have e : x^(Fintype.card ι)*(c*∏ i, (x⁻¹+u i)) = c*∏ i, (1+x*u i) := by
      rw [mul_left_comm,← card_univ,← prod_const,← prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun i hi => by rw [mul_add,mul_inv_cancel₀ hx.ne']
    rw [e] at t
    have v := mul_le_mul_of_nonneg_left t (pow_nonneg hx.le k)
    rwa [show x^k*(x^Fintype.card ι*(L*x⁻¹^k)) = L*x^Fintype.card ι by
      rw [inv_pow]; field_simp] at v

omit [Fintype ι] in
theorem tiltDen (hu : ∀ i, 0 ≤ u i) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (i : ι) (h : u i ≠ 0) : 0 < s + (1-s)*u i := by
  rcases hs.2.eq_or_lt with rfl | l
  · norm_num
  · exact add_pos_of_nonneg_of_pos hs.1 (mul_pos (sub_pos.mpr l) ((hu i).lt_of_ne h.symm))

omit [Fintype ι] in
theorem tiltContinuous (hu : ∀ i, 0 ≤ u i) :
    ContinuousOn (tilt u) (Set.Icc 0 1) := by
  apply continuousOn_pi.mpr
  intro i
  by_cases h : u i = 0
  · simp only [tilt,h,if_true]; exact continuousOn_const
  simp only [tilt,if_neg h]
  exact continuousOn_id.div (by fun_prop) fun s hs => (tiltDen hu hs i h).ne'

theorem tiltTarget (hu : ∀ i, 0 ≤ u i) (pos : 0 < L)
    (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ c*∏ i, (x+u i)) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, tilt u s ∈ slice ι k := by
  have d := capDegrees pos cap
  have hc : ContinuousOn (fun s => ∑ i, tilt u s i) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_pi.mp (tiltContinuous hu) i
  have z : (∑ i, tilt u 0 i) = ((univ.filter fun i => u i = 0).card:ℝ) := by
    simp [tilt]
  have o : (∑ i, tilt u 1 i) = (Fintype.card ι : ℝ) := by simp [tilt]
  have h := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
  obtain ⟨s,hs,e⟩ := h (show (k:ℝ) ∈ _ from
    ⟨z.le.trans (by exact_mod_cast d.1),(by rw [o]; exact_mod_cast d.2)⟩)
  refine ⟨s,hs,⟨?_,?_⟩,e⟩
  · intro i
    unfold tilt
    split
    · exact zero_le_one
    next h => exact div_nonneg hs.1 (tiltDen hu hs i h).le
  · intro i
    unfold tilt
    split
    · exact le_rfl
    next h =>
      exact (div_le_one (tiltDen hu hs i h)).mpr
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hs.2) (hu i)))
end Mass.Bits
