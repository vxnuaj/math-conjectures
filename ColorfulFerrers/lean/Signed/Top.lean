import Signed.Boundary
import Signed.Ridges

/-! Row signing and the boundary basis criterion. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I)) (R : Type) [CommRing R]
  (F : Finset (Point V))

def rowSigns : (Ridge V → R) ≃ₗ[R] (Ridge V → R) :=
  let f : (Ridge V → R) →ₗ[R] (Ridge V → R) :=
    { toFun := fun z r => sign e R univ r.1 * z r
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun a z => funext fun r => mul_left_comm _ a (z r) }
  LinearEquiv.ofInvolutive f (by
    intro z
    funext r
    change sign e R univ r.1 * (sign e R univ r.1 * z r) = z r
    rw [← mul_assoc,sign_sq,one_mul])

/-- Reindex the actual ridge faces, then change the signs of the rows. -/
def toUnsigned : Chains R F (Fintype.card I - 1) ≃ₗ[R] (Ridge V → R) :=
  (LinearEquiv.funCongrLeft R R (ridgeEquiv F)).trans (rowSigns e R)

omit [∀ i, Fintype (V i)] in
theorem toUnsigned_apply (z : Chains R F (Fintype.card I - 1)) (r : Ridge V) :
    toUnsigned e R F z r = sign e R univ r.1 * z (ridge F r) := rfl

omit [∀ i, Fintype (V i)] in
theorem fromUnsigned_apply (z : Ridge V → R) (r : Ridge V) :
    (toUnsigned e R F).symm z (ridge F r) = sign e R univ r.1 * z r := by
  have h := congrFun ((toUnsigned e R F).apply_symm_apply z) r
  rw [toUnsigned_apply] at h
  rw [← h, ← mul_assoc, sign_sq, one_mul]

omit [∀ i, Fintype (V i)] in
theorem signed_column (x : F) (r : Ridge V) :
    column e R F (top F x) (ridge F r) =
      if Law.line r.1 x.val = r.2 then sign e R univ r.1 else 0 := by
  change incidence e R (face univ x.val) (ridgeSet r) = _
  split
  · next h =>
      have hr : r = lineRidge r.1 x.val := by rw [lineRidge,h]
      rw [hr,ridge_line]
      exact incidence_face e R _ _ (mem_univ _)
  · next h => exact incidence_zero e R ((ridge_contains_iff r x.val).not.mpr h)

omit [∀ i, Fintype (V i)] in
theorem unsigned_column (x : F) :
    toUnsigned e R F (column e R F (top F x)) = Ferrers.col R x.val := by
  funext r
  rw [toUnsigned_apply,signed_column,Ferrers.col]
  split
  · exact sign_sq e R _ _
  · exact mul_zero _

theorem top_range :
    (LinearMap.range (differential e R F (Fintype.card I))).map (toUnsigned e R F).toLinearMap =
      Submodule.span R (Ferrers.col R '' (F : Set (Point V))) := by
  rw [differential,Fintype.range_linearCombination,Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := (top_bijective F).surjective t
    exact ⟨x.val,x.property,(unsigned_column e R F x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,Set.mem_range_self (top F ⟨x,hx⟩),unsigned_column e R F ⟨x,hx⟩⟩

/-- A column of the complete, signed boundary over the rationals. -/
def oriented (x : Point V) : Chains ℚ (univ : Finset (Point V)) (Fintype.card I - 1) :=
  column e ℚ univ (top univ ⟨x,mem_univ _⟩)

/-- Rational span of a subfamily inside the complete ridge chain group. -/
def rationalSpan := Submodule.span ℚ (oriented e '' (F : Set (Point V)))

/-- A basis of the column space of the complete oriented top boundary. -/
def SpanningTree (T : Finset (Point V)) : Prop :=
  LinearIndependent ℚ (fun x : T => oriented e x.val) ∧
  rationalSpan e T = LinearMap.range (differential e ℚ (univ : Finset (Point V)) (Fintype.card I))

theorem unsigned_span :
    (rationalSpan e F).map (toUnsigned e ℚ univ).toLinearMap =
      Submodule.span ℚ (Ferrers.col ℚ '' (F : Set (Point V))) := by
  have he : (toUnsigned e ℚ univ).toLinearMap ∘ oriented e =
      Ferrers.col (V := V) ℚ := funext fun x => unsigned_column e ℚ univ ⟨x,mem_univ _⟩
  rw [rationalSpan,Submodule.map_span,Set.image_image]
  exact congrArg (fun g => Submodule.span ℚ (g '' (F : Set (Point V)))) he

theorem rationalSpan_complete :
    rationalSpan e (univ : Finset (Point V)) =
      LinearMap.range (differential e ℚ (univ : Finset (Point V)) (Fintype.card I)) := by
  apply Submodule.map_injective_of_injective (f := (toUnsigned e ℚ univ).toLinearMap)
    (toUnsigned e ℚ univ).injective
  rw [unsigned_span,top_range]

theorem tree_iff (T : Finset (Point V)) : SpanningTree e T ↔ Ferrers.Tree T := by
  let f := (toUnsigned e ℚ (univ : Finset (Point V))).toLinearMap
  have inj : Injective f := (toUnsigned e ℚ univ).injective
  have eq : f ∘ (fun x : T => oriented e x.val) = (fun x : T => Ferrers.col ℚ x.val) :=
    funext fun x => unsigned_column e ℚ univ ⟨x.val,mem_univ _⟩
  unfold SpanningTree Ferrers.Tree
  rw [← f.linearIndependent_iff_of_injOn inj.injOn,eq,
    ← (Submodule.map_injective_of_injective inj).eq_iff]
  dsimp only [f]
  rw [unsigned_span, top_range, coe_univ, Set.image_univ]

/-- Equivalently, the selected top boundary has trivial kernel and its
image in common ridge coordinates is the image of the complete boundary. -/
theorem tree_iff_boundary (T : Finset (Point V)) :
    SpanningTree e T ↔ Injective (differential e ℚ T (Fintype.card I)) ∧
      (LinearMap.range (differential e ℚ T (Fintype.card I))).map
          (toUnsigned e ℚ T).toLinearMap =
        (LinearMap.range (differential e ℚ (univ : Finset (Point V)) (Fintype.card I))).map
          (toUnsigned e ℚ univ).toLinearMap := by
  rw [tree_iff,Ferrers.Tree,top_range,top_range,coe_univ,Set.image_univ,differential,
    ← linearIndependent_iff_injective_fintypeLinearCombination,
    ← linearIndependent_equiv (topEquiv T)]
  let f := (toUnsigned e ℚ T).toLinearMap
  have inj : Injective f := (toUnsigned e ℚ T).injective
  have eq : f ∘ (column e ℚ T ∘ topEquiv T) = (fun x : T => Ferrers.col ℚ x.val) :=
    funext fun x => unsigned_column e ℚ T x
  rw [← eq, f.linearIndependent_iff_of_injOn inj.injOn]

end Ferrers.Signed
