/- The theorem of alternatives for finitely many positively graded columns.
   See Alternative.md. -/
import Msverify.EstablishedBounds.Separation

namespace Msverify.Alternative
open EstablishedBounds

variable {R C : Type*} [Fintype R] [Fintype C]

def Solution (A : C → R → ℝ) (b : R → ℝ) : Prop :=
  ∃ x : C → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, x j * A j i = b i

theorem weak {A : C → R → ℝ} {b : R → ℝ} (h : Solution A b)
    (w : R → ℝ) (hw : ∀ j, 0 ≤ cost w (A j)) : 0 ≤ cost w b := by
  obtain ⟨x,hx,hb⟩ := h
  have he : cost w b = ∑ j, x j * cost w (A j) := by
    unfold cost
    simp_rw [← hb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hw j)

theorem graded (A : C → R → ℝ) (b w : R → ℝ) (hw : ∀ j, 1 ≤ cost w (A j)) :
    Solution A b ↔ ∀ y : R → ℝ, (∀ j, 0 ≤ cost y (A j)) → 0 ≤ cost y b := by
  classical
  refine ⟨weak,fun H => ?_⟩
  let m := |cost w b| + 1
  have hm : 0 < m := by unfold m; positivity
  have hb : cost w b < m := by unfold m; linarith [le_abs_self (cost w b)]
  let v : Option C → R → ℝ := fun j => match j with
    | none => 0
    | some j => fun i => m * A j i
  have h : b ∈ convexHull ℝ (v '' { _j | True }) := by
    apply (route_hull_iff_cost v (fun _ => True) b).mpr
    intro y
    by_cases hy : 0 ≤ cost y b
    · exact ⟨none,trivial,by simpa [v,cost] using hy⟩
    by_contra! hn
    let z := fun i => m * y i - cost y b * w i
    have hz (x : R → ℝ) : cost z x = m * cost y x - cost y b * cost w x := by
      change (∑ i, (m * y i - cost y b * w i) * x i) = _
      simp only [cost, Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hA (j : C) : 0 ≤ cost z (A j) := by
      have h' := hn (some j) trivial
      have he : cost y (v (some j)) = m * cost y (A j) := by
        simp only [v,cost,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [he] at h'
      rw [hz]
      nlinarith [hw j]
    have h' := H z hA
    rw [hz] at h'
    nlinarith
  obtain ⟨x,hx,_,_,he⟩ := (route_hull_iff_weights _ _ _).mp h
  refine ⟨fun j => x (some j) * m,fun j => mul_nonneg (hx _) hm.le,fun i => ?_⟩
  specialize he i
  rw [Fintype.sum_option] at he
  simpa [v,mul_assoc] using he

end Msverify.Alternative
