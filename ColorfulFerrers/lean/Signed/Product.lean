import Signed.Mass

/-! The product of the normalized masses of allowed completions of actual ridges. -/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

def ridgeProduct (p : Law V) (F : Finset (Point V)) : ℝ :=
  ∏ r : Ridge V, ∑ x ∈ F, if ridgeSet r ⊆ face univ x then p.p r.1 (x r.1) else 0

theorem ridgeProduct_eq (p : Law V) (o : Point V) (F : Finset (Point V)) :
    ridgeProduct p F = density p o univ (fun x => x ∉ F) := by
  rw [ridgeProduct,Fintype.prod_sigma,density,grid_full]
  refine prod_congr rfl fun i _ => ?_
  have him : (univ : Finset (Point V)).image (Law.line i) = univ := by
    ext l
    let d := Equiv.piSplitAt i V
    have hl : Law.line i (d.symm (o i,l)) = l := congrArg Prod.snd (d.apply_symm_apply (o i,l))
    exact iff_of_true (mem_image.mpr ⟨_,mem_univ _,hl⟩) (mem_univ _)
  rw [him]
  refine prod_congr rfl fun l _ => ?_
  refine Eq.trans ?_ (sum_subset (subset_univ F) ?_)
  · refine sum_congr rfl fun x hx => ?_
    simp [ridge_contains_iff,hx]
  · intro x _ hx
    exact if_neg (fun h => h.2 hx)

variable [Nontrivial I] (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ)
  (hw : ∀ i a, 0 < w i a) (F : Finset (Point V))

theorem ferrers :
    let h := ridgeProduct (normal w hw) F
    0 < tau e w univ ∧ tau e w F / tau e w univ ≤ h ∧
      (tau e w F / tau e w univ = h ↔ h = 0 ∨ Ample univ (fun x => x ∉ F)) := by
  let o := Classical.arbitrary (Point V)
  rw [ridgeProduct_eq _ o]
  exact ⟨tau_pos e w hw, containment e w hw o F⟩

end Ferrers.Signed
