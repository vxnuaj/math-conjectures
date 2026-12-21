import Ferrers.Mass
import Bipartite.Connectivity

/-! Deleting one row of the signed incidence matrix gives coordinates
    for an integral basis of the full lattice. -/

noncomputable section
open Finset Sum Module
namespace Ferrers.Bipartite
variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- Remaining vertices after deleting the row at `r`. -/
abbrev Others (r : A ⊕ B) := {v : A ⊕ B // v ≠ r}

def deleteRow (r : A ⊕ B) : lattice (Label A B) →ₗ[ℤ] (Others r → ℤ) :=
  LinearMap.pi fun i => (evaluate ℤ i.val).comp (lattice _).subtype

variable [Fintype A] [Fintype B]

theorem signed_total (z : lattice (Label A B)) : ∑ v, evaluate ℤ v z.val = 0 := by
  let f := ∑ v : A ⊕ B, evaluate ℤ v
  have h : lattice (Label A B) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := (points A B).surjective p
    apply LinearMap.mem_ker.mpr
    simp [f, LinearMap.sum_apply, col_vertex, evaluate_vertex]
  simpa only [f, LinearMap.sum_apply] using LinearMap.mem_ker.mp (h z.property)

theorem deleteRow_injective (r : A ⊕ B) : Function.Injective (deleteRow r) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hv (v : A ⊕ B) (hne : v ≠ r) : evaluate ℤ v z.val = 0 :=
    congrFun hz ⟨v,hne⟩
  have hr := signed_total z
  rw [sum_eq_single_of_mem r (mem_univ _) (fun v _ => hv v)] at hr
  apply Subtype.ext
  funext i
  obtain ⟨v,rfl⟩ := (ridge A B).surjective i
  have h : evaluate ℤ v z.val = 0 := by
    by_cases e : v = r
    · exact e.symm ▸ hr
    · exact hv v e
  change side ℤ v * z.val (ridge A B v) = 0 at h
  cases v <;> simpa [side] using h

variable [Nonempty A] [Nonempty B]

theorem deleteRow_surjective (r : A ⊕ B) : Function.Surjective (deleteRow r) := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← (Pi.basisFun ℤ (Others r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  refine ⟨⟨vertex ℤ v.val - vertex ℤ r, vertex_difference ℤ v.val r⟩, ?_⟩
  funext u
  change evaluate ℤ u.val (vertex ℤ v.val - vertex ℤ r) = _
  simp [evaluate_vertex, u.property, Pi.single_apply, Subtype.val_inj]

def rootBasis (r : A ⊕ B) : Basis (Others r) ℤ (lattice (Label A B)) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective (deleteRow r)
    ⟨deleteRow_injective r, deleteRow_surjective r⟩)

/-- Oriented edge incidence, with sign `+` at the row endpoint. -/
def incidence (v : A ⊕ B) (a : A) (b : B) : ℝ :=
  (if v = inl a then 1 else 0) - (if v = inr b then 1 else 0)

theorem coords_vertex {r : A ⊕ B} (i : Others r) (a : A) (b : B) :
    realify ℝ (coords (rootBasis r)) i (points A B (a,b)) = incidence i.val a b := by
  simp only [realify, coords, Matrix.map_apply, Matrix.of_apply, rootBasis,
    Basis.ofEquivFun_repr_apply]
  change (evaluate ℤ i.val (Ferrers.col ℤ (points A B (a,b))) : ℝ) = _
  simp [col_vertex, evaluate_vertex, incidence]

end Ferrers.Bipartite
