import Covering.Credit

/-! A one-sided bound uniform in the total mass of the eligible labels.
The slope 1/(1+u) permits u growing at small demand. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube.Focus

def slope (p u : ℝ) := p / (1+u)

variable {X Y : Type} [Fintype Y] [DecidableEq Y]
    {p u b a C : ℝ}

lemma slope_nn (hp : 0 ≤ p) (hu : 0 ≤ u) : 0 ≤ slope p u := by
  unfold slope
  positivity

lemma one_bit (hp : 0 ≤ p) (hu : 0 ≤ u) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    p * exp (u*a*(slope p u - 1)) + (1-p)*exp (u*a*slope p u) ≤ 1 := by
  have h0 := ha.1
  have hu' : 0 < 1 + u := by positivity
  have h1 : (1+u*a)*exp (-(u*a)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (show 1+u*a ≤ exp (u*a) by
      linarith [add_one_le_exp (u*a)]) (exp_pos _).le).trans
    rw [← exp_add,add_neg_cancel,exp_zero]
  have h2 : exp (-(u*a)) ≤ 1 - u*a/(1+u) := by
    have he := mul_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hu ha.2))
      (sub_nonneg.mpr (exp_le_one_iff.mpr (show -(u*a) ≤ 0 by
        exact neg_nonpos.mpr (mul_nonneg hu h0))))
    rw [le_sub_comm, div_le_iff₀ hu']
    linarith
  have h3 : p * exp (-(u*a)) + (1-p) ≤ exp (-(u*a*slope p u)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [slope]
    have h := mul_le_mul_of_nonneg_left h2 hp
    field_simp at h ⊢
    linarith
  rw [mul_sub,mul_one,sub_eq_add_neg,exp_add,mul_left_comm p,
    mul_comm (1-p),← mul_add]
  apply (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans
  rw [← exp_add,add_neg_cancel,exp_zero]

theorem excess_bound (w : Y → ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (b : ℝ) :
    risk (fun _ : Y => p) (fun s => b < ∑ i, w i * (slope p u - bit s i)) ≤ exp (-(u*b)) := by
  let v (s : Y → Bool) := ∑ i, w i * (slope p u - bit s i)
  let f (i : Y) (c : Bool) := exp (u * w i * (slope p u - if c then 1 else 0))
  have e (s) : exp (u*v s) = ∏ i, f i (s i) := by
    unfold v
    rw [mul_sum,exp_sum]
    exact prod_congr rfl fun i _ => by rw [← mul_assoc]; rfl
  have mg : ∑ s, mass (fun _ : Y => p) s * exp (u*v s) ≤ 1 := by
    simp_rw [e]
    rw [factor]
    apply prod_le_one
    · intro i _
      have := hp.1
      have := sub_nonneg.mpr hp.2
      unfold f
      positivity
    intro i _
    simpa [f] using one_bit hp.1 hu (hw i)
  apply le_of_mul_le_mul_right _ (exp_pos (u*b))
  rw [← exp_add,neg_add_cancel,exp_zero]
  apply le_trans _ mg
  rw [risk,sum_mul]
  apply sum_le_sum
  intro s _
  have h := mass_nonneg (X := Y) (fun _ => hp) s
  split
  next hv => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hv.le hu)) h
  rw [zero_mul]
  exact mul_nonneg h (exp_pos _).le

/-- The set F may already have been restricted to eligible singletons. -/
theorem test_bound (F : Finset X) (g : X → Y) (w : X → ℝ)
    (inj : Set.InjOn g F) (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (hc : 0 < C) (hw : ∀ i ∈ F, w i ∈ Set.Icc (0:ℝ) C) (b : ℝ) :
    risk (fun _ : Y => p) (fun s => b < ∑ i ∈ F, w i * (slope p u - bit s (g i))) ≤
      exp (-(u * (b/C))) := by
  let a (y : Y) := (∑ i ∈ F with g i = y, w i) / C
  have ha (y) : a y ∈ Set.Icc (0:ℝ) 1 := by
    by_cases h : (F.filter fun i => g i = y).Nonempty
    · obtain ⟨i,hi⟩ := h
      have h' := mem_filter.mp hi
      have he : (F.filter fun i => g i = y) = {i} :=
        eq_singleton_iff_unique_mem.mpr ⟨hi,fun j hj => inj (mem_filter.mp hj).1 h'.1
          ((mem_filter.mp hj).2.trans h'.2.symm)⟩
      dsimp only [a]
      rw [he,sum_singleton]
      exact ⟨div_nonneg (hw _ h'.1).1 hc.le,(div_le_one hc).mpr (hw _ h'.1).2⟩
    simp [a,not_nonempty_iff_eq_empty.mp h]
  have he (s : Y → Bool) : (∑ y, a y*(slope p u - bit s y)) =
      (∑ i ∈ F, w i * (slope p u - bit s (g i))) / C := by
    rw [← sum_fiberwise F g (fun i => w i * (slope p u - bit s (g i))),div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [a]
    rw [div_mul_eq_mul_div,sum_mul,div_eq_mul_inv]
    congr 1
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  have H := excess_bound a hp hu ha (b/C)
  simp_rw [he,div_lt_div_iff_of_pos_right hc] at H
  exact H
end Cube.Focus
