import Ferrers.Deficit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Convex comparison for a majorizing diagonal

We use the matrix functional calculus for the exact trace on the left
of equation (16). The interval may be a singleton, a case in which the
derivative on the ambient line need not be nonnegative.
-/

open Matrix Finset
noncomputable section
namespace Ferrers.Enumeration
variable {f : ℝ → ℝ} {S : Set ℝ}

theorem interval_support (hf : ConvexOn ℝ S f)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f x + deriv f x * (y-x) ≤ f y := by
  rcases lt_trichotomy x y with h|h|h
  · have e := hf.deriv_le_slope hx hy h (hd x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at e
    linarith only [e]
  · simp [h]
  · have e := hf.slope_le_deriv hy hx h (hd x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at e
    linarith only [e]

theorem interval_deriv (hf : ConvexOn ℝ S f) (hm : MonotoneOn f S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hs : S.Nontrivial) {x : ℝ} (hx : x ∈ S) : 0 ≤ deriv f x := by
  obtain ⟨y,hy,ne⟩ := hs.exists_ne x
  have u : UniqueDiffWithinAt ℝ S x := by
    rcases ne.lt_or_gt with h|h
    · exact (uniqueDiffOn_Icc h x ⟨h.le,le_rfl⟩).mono (hf.1.ordConnected.out hy hx)
    · exact (uniqueDiffOn_Icc h x ⟨le_rfl,h.le⟩).mono (hf.1.ordConnected.out hx hy)
  rw [← (hd x hx).derivWithin u]
  exact hm.derivWithin_nonneg

variable {X : Type} [Fintype X] [DecidableEq X]

theorem diagonal_jensen (M : Matrix X X ℝ) (h : M.IsHermitian)
    (hf : ConvexOn ℝ S f) (hz : ∀ j, h.eigenvalues j ∈ S) (i : X) :
    M i i ∈ S ∧ f (M i i) ≤ cfc f M i i := by
  let U := h.eigenvectorUnitary
  let a := fun j => U.val i j ^ 2
  have nn (j) (_ : j ∈ (univ : Finset X)) : 0 ≤ a j := sq_nonneg _
  have sum : ∑ j, a j = 1 := by
    have e : U.val * U.valᴴ = 1 := U.property.2
    simpa [Matrix.mul_apply, a, sq] using congrArg (fun R : Matrix X X ℝ => R i i) e
  have entry (z : X → ℝ) :
      Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U (diagonal z) i i = ∑ j, a j • z j := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    simp [a, mul_diagonal]
    ring
  have e : M i i = ∑ j, a j • h.eigenvalues j := by
    refine Eq.trans ?_ (entry _)
    exact congrArg (fun R : Matrix X X ℝ => R i i) h.spectral_theorem
  rw [h.cfc_eq, e]
  refine ⟨hf.1.sum_mem nn sum (fun j _ => hz j), ?_⟩
  exact (hf.map_sum_le nn sum (fun j _ => hz j)).trans_eq
    (entry (fun j => f (h.eigenvalues j))).symm

/-- All three inequalities in (16). -/
theorem convex_comparison {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (h : M.IsHermitian)
    (b : Fin n → ℝ) (ord : Antitone b) (dom : Dominates (fun i => M i i) b)
    (hf : ConvexOn ℝ S f) (hm : MonotoneOn f S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) (hz : ∀ i, h.eigenvalues i ∈ S)
    (hb : ∀ i, b i ∈ S) :
    let T := ∑ i, (f (b i) + deriv f (b i) * (M i i - b i))
    (cfc f M).trace ≥ ∑ i, f (M i i) ∧
    (∑ i, f (M i i)) ≥ T ∧ T ≥ ∑ i, f (b i) := by
  have e := diagonal_jensen M h hf hz
  refine ⟨sum_le_sum fun i _ => (e i).2,
    sum_le_sum fun i _ => interval_support hf hd (hb i) (e i).1, ?_⟩
  rw [sum_add_distrib]
  apply le_add_of_nonneg_right
  by_cases hs : S.Subsingleton
  · exact (sum_eq_zero fun i _ => by rw [hs (e i).1 (hb i), sub_self, mul_zero]).ge
  exact dom (fun i => deriv f (b i))
    (fun i j hij => hf.monotoneOn_deriv hd (hb j) (hb i) (ord hij))
    (fun i => interval_deriv hf hm hd (Set.not_subsingleton_iff.mp hs) (hb i))

end Ferrers.Enumeration
