import Signed.Homology
import Ferrers

/-! The manuscript's weighted count with Mathlib homology orders. -/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
  (o : Point V) (F : Finset (Point V))

/-- Vertex weight of the simplex corresponding to a tuple. -/
def faceWeight (x : Point V) := ∏ v ∈ face univ x, w v.1 v.2

omit [Nontrivial I] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem faceWeight_eq (x : Point V) : faceWeight w x = ∏ i, w i (x i) := by
  rw [faceWeight,face,prod_image]
  exact fun _ _ _ _ he => (Sigma.mk.inj he).1

/-- Weighted spanning-tree sum over all subsets of the allowed top faces. -/
def tau : ℝ :=
  ∑ T ∈ F.powerset, if SpanningTree e T then
    (Nat.card (Homology e T) : ℝ)^2 * ∏ x ∈ T, faceWeight w x else 0

theorem tau_deficient (h : rationalSpan e F ≠ rationalSpan e univ) : tau e w F = 0 := by
  refine sum_eq_zero fun T ht => if_neg ?_
  intro hT
  have h₁ : rationalSpan e T ≤ rationalSpan e F :=
    Submodule.span_mono (Set.image_mono (coe_subset.mpr (mem_powerset.mp ht)))
  have h₂ : rationalSpan e F ≤ rationalSpan e univ :=
    Submodule.span_mono (Set.image_mono (coe_subset.mpr (subset_univ _)))
  rw [hT.2,← rationalSpan_complete] at h₁
  exact h (le_antisymm h₂ h₁)

theorem tau_rank_lt
    (h : Module.finrank ℚ (rationalSpan e F) < Module.finrank ℚ (rationalSpan e (univ : Finset (Point V)))) :
    tau e w F = 0 :=
  tau_deficient e w F (fun he => by rw [he] at h; exact lt_irrefl _ h)

theorem tau_eq_mass : tau e w F = Ferrers.mass w (fun x => x ∉ F) := by
  unfold tau Ferrers.mass
  refine Eq.trans ?_ (sum_subset (subset_univ F.powerset) ?_)
  · refine sum_congr rfl fun T ht => ?_
    have hsub := mem_powerset.mp ht
    have ha : ∀ x ∈ T, ¬ x ∉ F := fun _ hx => not_not.mpr (hsub hx)
    simp only [tree_iff,order_eq_index,faceWeight_eq]
    by_cases h : Ferrers.Tree T
    · rw [if_pos h,if_pos ⟨h,ha⟩]
    · rw [if_neg h,if_neg (fun hh => h hh.1)]
  · intro T _ hn
    refine if_neg fun h => hn (mem_powerset.mpr ?_)
    exact fun x hx => not_not.mp (h.2 x hx)

theorem tau_complete : tau e w univ = Ferrers.mass w (fun _ => False) := by
  rw [tau_eq_mass]
  simp

theorem tau_ratio :
    tau e w F / tau e w univ = Ferrers.ratio w (fun x => x ∉ F) := by
  rw [tau_complete,tau_eq_mass,Ferrers.ratio]

include hw in
theorem tau_pos : 0 < tau e w univ := by
  rw [tau_complete]
  exact mass_positive w hw

/-- Every positive weighting of the complete family admits a tree. -/
theorem tree_exists : ∃ T : Finset (Point V), SpanningTree e T := by
  by_contra! hn
  have hp := tau_pos e (V := V) (fun _ _ => 1) (fun _ _ => one_pos)
  simp [tau,hn] at hp

theorem tau_minor :
    tau e w F / tau e w univ = Ferrers.minor (normal w hw) o univ (fun x => x ∉ F) := by
  rw [tau_ratio]
  exact bridge w hw o _

theorem containment :
    let P := fun x => x ∉ F
    let h := density (normal w hw) o univ P
    tau e w F / tau e w univ ≤ h ∧
      (tau e w F / tau e w univ = h ↔ h = 0 ∨ Ample univ P) := by
  rw [tau_ratio]
  exact Ferrers.colorful_ferrers w hw o _

end Ferrers.Signed
