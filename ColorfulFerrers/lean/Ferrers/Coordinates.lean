import Ferrers.Binet
import Ferrers.Trees
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open Matrix Finset Function Module
noncomputable section
namespace Ferrers
variable {R Y X : Type} [Fintype R] [DecidableEq R] [Fintype Y] [Fintype X]

def realify (k : Type) [CommRing k] (U : Matrix Y R ℤ) : Matrix Y R k :=
  U.map (Int.castRingHom k)

omit [Fintype Y] [DecidableEq R] [Fintype X] in
theorem realify_mul (k : Type) [CommRing k] (U : Matrix Y R ℤ) (A : Matrix R X ℤ) :
    realify k (U * A) = realify k U * realify k A := by
  ext
  simp [realify, Matrix.mul_apply]

omit [Fintype Y] in
theorem det_cast (k : Type) [CommRing k] (A : Matrix R R ℤ) :
    (realify k A).det = (A.det : k) := ((Int.castRingHom k).map_det A).symm

theorem cast_inj (k : Type) [Field k] [CharZero k] (U : Matrix Y R ℤ)
    (h : LinearIndependent ℤ U.col) : Injective (realify k U).mulVec := by
  have ne : (Uᵀ * U).det ≠ 0 := by
    intro z
    obtain ⟨v,nv,eq⟩ := exists_mulVec_eq_zero_iff.mpr z
    rw [← mulVec_mulVec] at eq
    have zero : v ⬝ᵥ Uᵀ *ᵥ U *ᵥ v = 0 := by rw [eq,dotProduct_zero]
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_self_eq_zero] at zero
    exact nv ((mulVec_injective_iff.mpr h) (zero.trans (mulVec_zero U).symm))
  have nk : (realify k (Uᵀ * U)).det ≠ 0 := by
    rw [det_cast]; exact_mod_cast ne
  rw [realify_mul] at nk
  intro a b eq
  apply mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero nk)
  rw [← mulVec_mulVec, ← mulVec_mulVec,eq]

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def lattice (V : I → Type) [∀ i, DecidableEq (V i)] :=
  Submodule.span ℤ (Set.range (Ferrers.col (V := V) ℤ))

def boundary (V : I → Type) [∀ i, DecidableEq (V i)] (k : Type) [Zero k] [One k] :=
  Matrix.of fun l x => Ferrers.col (V := V) k x l

def generator (x : Point V) : lattice V :=
  ⟨Ferrers.col ℤ x,Submodule.subset_span (Set.mem_range_self x)⟩

variable (b : Basis R ℤ (lattice V))

def coords := Matrix.of fun i (x : Point V) => b.repr (generator x) i
def inclusion := Matrix.of fun l j => (b j).val l

omit [Fintype R] [DecidableEq R] [∀ i, Fintype (V i)] in
theorem incl_indep : LinearIndependent ℤ (inclusion b).col :=
  b.linearIndependent.map' (lattice V).subtype
    (LinearMap.ker_eq_bot.mpr (lattice V).injective_subtype)

omit [DecidableEq R] [∀ i, Fintype (V i)] in
theorem decompose : inclusion b * coords b = boundary V ℤ := by
  ext i x
  have h := congrArg (fun z : lattice V => z.val i) (b.sum_repr (generator x))
  simpa [-Basis.sum_repr,Matrix.mul_apply,inclusion,coords,Submodule.coe_sum,Finset.sum_apply,
    mul_comm,boundary,generator] using h

omit [DecidableEq R] [∀ i, Fintype (V i)] in
theorem reassemble (k : Type) [CommRing k] :
    realify k (inclusion b) * realify k (coords b) = boundary V k := by
  rw [← realify_mul, decompose]
  ext l x
  simp [realify,boundary,Ferrers.col]

theorem right_section : ∃ C : Matrix (Point V) R ℤ, coords b * C = 1 := by
  have ex (i : R) := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (b i).property
  choose c hc using ex
  let C := Matrix.of fun x i => c i x
  have he : boundary V ℤ * C = inclusion b := by
    ext l i
    have h := congrFun (hc i) l
    simpa [C,boundary,inclusion, Matrix.mul_apply, Finset.sum_apply,mul_comm] using h
  rw [← decompose b, Matrix.mul_assoc] at he
  refine ⟨C,?_⟩
  have inj := mulVec_injective_iff.mpr (incl_indep b)
  ext i j
  have h : (coords b * C).col j = (1 : Matrix R R ℤ).col j := by
    apply inj
    change (inclusion b * (coords b * C)).col j = (inclusion b * (1 : Matrix R R ℤ)).col j
    rw [he,Matrix.mul_one]
  exact congrFun h i

theorem section_cast (k : Type) [CommRing k] :
    ∃ C : Matrix (Point V) R k, realify k (coords b) * C = 1 := by
  obtain ⟨C,hc⟩ := right_section b
  refine ⟨realify k C, ?_⟩
  rw [← realify_mul,hc]
  ext a d
  simp [realify,one_apply]

theorem rational_span :
    Submodule.span ℚ (Set.range (Ferrers.col (V := V) ℚ)) =
    Submodule.span ℚ (Set.range (realify ℚ (inclusion b)).col) := by
  obtain ⟨C,hc⟩ := section_cast b ℚ
  have aux {J K : Type} [Fintype K] (U : Matrix (Ridge V) K ℚ) (A : Matrix K J ℚ) :
      Submodule.span ℚ (Set.range (U*A).col) ≤ Submodule.span ℚ (Set.range U.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨A.col j,?_⟩
    ext l
    simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
  have hu := reassemble b ℚ
  have hr := congrArg (fun M => M * C) hu
  rw [Matrix.mul_assoc,hc,Matrix.mul_one] at hr
  change Submodule.span ℚ (Set.range (boundary V ℚ).col) = _
  exact le_antisymm (hu ▸ aux _ (realify ℚ (coords b))) (hr.symm ▸ aux (boundary V ℚ) C)
end Ferrers
