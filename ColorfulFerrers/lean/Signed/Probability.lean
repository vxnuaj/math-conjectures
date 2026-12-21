import Signed.Main

/-!
# The two containment experiments

The first experiment samples a spanning tree. The second samples one
completion at each ridge, independently. Their sample spaces are subtypes
of actual trees and completions, respectively.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed
open Stab

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e e' : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ)
  (hw : ∀ i a, 0 < w i a) (F : Finset (Point V))

theorem tree_order_iff (T : Finset (Point V)) :
    SpanningTree e T ↔ SpanningTree e' T := by rw [tree_iff,tree_iff]

def orderEquiv : Homology e F ≃ₗ[ℤ] Homology e' F :=
  (homologyEquiv e F).trans (homologyEquiv e' F).symm

theorem tau_order : tau e w F = tau e' w F := by rw [tau_eq_mass,tau_eq_mass]

theorem sum_indicator {A : Type} [Fintype A] (P : A → Prop)
    [DecidablePred P] (f : A → ℝ) :
    ∑ x : Subtype P, f x.val = ∑ x, if P x then f x else 0 := by
  rw [← sum_filter, sum_subtype _ (p := P) (by simp)]

abbrev TreeSample (e : I ≃ Fin (Fintype.card I)) (V : I → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] :=
  {T : Finset (Point V) // SpanningTree e T}

def treeWeight (T : Finset (Point V)) :=
  (Nat.card (Homology e T) : ℝ)^2 * ∏ x ∈ T, faceWeight w x

include hw in
theorem treeWeight_pos (T : TreeSample e V) : 0 < treeWeight e w T.val := by
  haveI := homology_finite e T.val T.property
  have ho : 0 < (Nat.card (Homology e T.val) : ℝ) := by exact_mod_cast Nat.card_pos
  exact mul_pos (pow_pos ho _) (prod_pos fun x _ => prod_pos fun v _ => hw v.1 v.2)

omit [∀ i, Nonempty (V i)] in
theorem sum_treeWeight : ∑ T : TreeSample e V, treeWeight e w T.val = tau e w univ := by
  rw [sum_indicator (SpanningTree e) (treeWeight e w),tau,powerset_univ]
  rfl

def treeLaw : Stab.Dist (TreeSample e V) where
  p T := treeWeight e w T.val / tau e w univ
  nn T := (div_pos (treeWeight_pos e w hw T) (tau_pos e w hw)).le
  total := by rw [← sum_div,sum_treeWeight,div_self (tau_pos e w hw).ne']

theorem tree_probability :
    (treeLaw e w hw).mass (fun T => T.val ⊆ F) = tau e w F / tau e w univ := by
  let f := fun T : Finset (Point V) => if T ⊆ F then treeWeight e w T else 0
  have he : ∑ T : TreeSample e V, f T.val = tau e w F := by
    rw [sum_indicator (SpanningTree e) f,tau]
    symm
    refine Eq.trans ?_ (sum_subset (subset_univ F.powerset) ?_)
    · refine sum_congr rfl fun T ht => ?_
      simp only [f,if_pos (mem_powerset.mp ht),treeWeight]
    · intro T _ ht
      simp [f,mem_powerset.not.mp ht]
  rw [← he,sum_div,Dist.mass,Dist.avg]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : T.val ⊆ F <;> simp [treeLaw,f,h]

/-- A top face containing the ridge in the complete colorful complex. -/
abbrev Completion (r : Ridge V) := {x : Point V // ridgeSet r ⊆ face univ x}

/-- The new vertex gives the only free label of a completion. -/
def completionEquiv (r : Ridge V) : Completion r ≃ V r.1 :=
  let d := Equiv.piSplitAt r.1 V
  { toFun x := x.val r.1
    invFun a := ⟨d.symm (a,r.2), (ridge_contains_iff _ _).mpr
      (congrArg Prod.snd (d.apply_symm_apply (a,r.2)))⟩
    left_inv x := by
      apply Subtype.ext
      apply d.injective
      rw [d.apply_symm_apply]
      exact Prod.ext rfl ((ridge_contains_iff _ _).mp x.property).symm
    right_inv a := congrArg Prod.fst (d.apply_symm_apply (a,r.2)) }

def completionLaw (r : Ridge V) : Stab.Dist (Completion r) where
  p x := (normal w hw).p r.1 (x.val r.1)
  nn x := ((normal w hw).pos r.1 (x.val r.1)).le
  total := ((completionEquiv r).sum_comp ((normal w hw).p r.1)).trans (normal_full w hw r.1)

omit [Nontrivial I] in
theorem completion_probability (r : Ridge V) :
    (completionLaw w hw r).mass (fun x => x.val ∈ F) =
      ∑ x ∈ F, if ridgeSet r ⊆ face univ x then (normal w hw).p r.1 (x r.1) else 0 := by
  let f := fun x : Point V => (normal w hw).p r.1 (x r.1) * (if x ∈ F then 1 else 0)
  have hs : (completionLaw w hw r).mass (fun x => x.val ∈ F) = ∑ x : Completion r, f x.val := by
    rw [Dist.mass,Dist.avg]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x.val ∈ F <;> simp [h,f,completionLaw]
  rw [hs]
  rw [sum_indicator (fun x => ridgeSet r ⊆ face univ x) f]
  symm
  refine Eq.trans ?_ (sum_subset (subset_univ F) ?_)
  · exact sum_congr rfl fun x hx => by simp [f,hx]
  · intro x _ hx
    simp [f,hx]

def choices : Stab.Dist (∀ r : Ridge V, Completion r) :=
  Dist.tensor (completionLaw w hw)

omit [Nontrivial I] in
/-- Independence holds for every rectangle of events, one per ridge. -/
theorem independent (P : ∀ r : Ridge V, Completion r → Prop) :
    (choices w hw).mass (fun g => ∀ r, P r (g r)) =
      ∏ r, (completionLaw w hw r).mass (P r) := by
  let f := fun (r : Ridge V) (x : Completion r) =>
    (completionLaw w hw r).p x * (if P r x then 1 else 0)
  change _ = ∏ r, ∑ x, f r x
  rw [Fintype.prod_sum,Dist.mass,Dist.avg]
  refine sum_congr rfl fun g _ => ?_
  simp only [choices,Dist.tensor,f,prod_mul_distrib,prod_boole,mem_univ,forall_const]
  split_ifs <;> rfl

omit [Nontrivial I] in
theorem choices_probability :
    (choices w hw).mass (fun g => ∀ r, (g r).val ∈ F) = ridgeProduct (normal w hw) F := by
  rw [independent w hw (fun _ x => x.val ∈ F)]
  exact prod_congr rfl fun r _ => completion_probability w hw F r

/-- Containment probabilities and the exact equality criterion. -/
theorem probability_main :
    let t := (treeLaw e w hw).mass (fun T => T.val ⊆ F)
    let c := (choices w hw).mass (fun g => ∀ r, (g r).val ∈ F)
    t ≤ c ∧ (t = c ↔ c = 0 ∨ BoxTest (fun x => x ∉ F)) := by
  rw [tree_probability,choices_probability]
  exact (main e w hw F).2

end Ferrers.Signed
