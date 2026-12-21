import Signed.Boundary
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The augmented chain complex and its homology

We shift the conventional degree up by one, so that the empty face is in degree zero.
The simplicial homology group of interest is Mathlib homology at chain index
`Fintype.card I - 1`, the simplicial dimension `d-2`.
-/

noncomputable section
open Finset CategoryTheory
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (e : I ≃ Fin (Fintype.card I)) (F : Finset (Point V))

def reduced : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (Chains ℤ F k))
    (fun k => ModuleCat.ofHom (differential e ℤ F (k+1)))
    (fun k => ModuleCat.hom_ext (differential_squared e ℤ F (k+2)))

theorem reduced_d (k : ℕ) : (reduced e F).d (k+1) k =
    ModuleCat.ofHom (differential e ℤ F (k+1)) :=
  ChainComplex.of_d (fun n : ℕ => ModuleCat.of ℤ (Chains ℤ F n))
    (fun n => ModuleCat.ofHom (differential e ℤ F (n+1))) k

def window (k : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.moduleCatMk _ _ (differential_squared e ℤ F k)

theorem reduced_window (k : ℕ) (hk : 2 ≤ k) :
    (reduced e F).sc' k (k-1) (k-1-1) = window e F k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  change ShortComplex.mk ((reduced e F).d (n+2) (n+1)) ((reduced e F).d (n+1) n) _ =
    window e F (n+2)
  simp only [reduced_d]
  rfl

/-- Integral reduced simplicial homology in degree `d-2`. -/
abbrev Homology := ((reduced e F).homology (Fintype.card I - 1) : Type)

def cycles := LinearMap.ker (differential e ℤ F (Fintype.card I - 1))

def boundaries := LinearMap.range (differential e ℤ F (Fintype.card I))

theorem boundaries_le_cycles : boundaries e F ≤ cycles e F :=
  LinearMap.range_le_ker_iff.mpr (differential_squared e ℤ F _)

def homologyWindow :
    (reduced e F).homology (Fintype.card I - 1) ≅ (window e F (Fintype.card I)).homology := by
  have h : 2 ≤ Fintype.card I := Fintype.one_lt_card
  refine (reduced e F).homologyIsoSc' (Fintype.card I) _ (Fintype.card I - 1 - 1)
    (ComplexShape.prev_eq' _ ?_) (ComplexShape.next_eq' _ ?_) ≪≫
    ShortComplex.homologyMapIso (eqToIso (reduced_window e F _ h))
  · change Fintype.card I - 1 + 1 = Fintype.card I
    omega
  · change Fintype.card I - 1 - 1 + 1 = Fintype.card I - 1
    omega

/-- Mathlib's homology comparison identifies the homology with cycles modulo boundaries. -/
def homologyQuotient : Homology e F ≃ₗ[ℤ]
    (cycles e F) ⧸ (boundaries e F).comap (cycles e F).subtype := by
  let S := window e F (Fintype.card I)
  let f := differential e ℤ F (Fintype.card I)
  have hf : ∀ x, f x ∈ cycles e F := fun x => boundaries_le_cycles e F ⟨x,rfl⟩
  exact (homologyWindow e F ≪≫ S.moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict (cycles e F) f hf))

end Ferrers.Signed
