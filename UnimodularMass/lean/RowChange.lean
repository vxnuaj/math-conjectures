import CompleteMinors
import RayFormula
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.UnimodularRows
variable {n r : ℕ} {A : Mat r n} {B : Mat r r}

theorem signMul {a c : ℤ} (u : IsUnit a) (p : c ∈ Set.range SignType.cast) :
    a*c ∈ Set.range SignType.cast := by
  rcases Int.isUnit_iff.mp u with rfl|rfl
  · simpa
  obtain ⟨s,rfl⟩ := p
  exact ⟨-s,by simp⟩

theorem normalize (h : UnimodularRows A) {f : Fin r → Fin n}
    (u : IsUnit (A.submatrix id f).det) :
    ((A.submatrix id f)⁻¹ * A).IsTotallyUnimodular := by
  let T := A.submatrix id f
  have e (g : Fin r → Fin n) : (T⁻¹ * A).submatrix id g = T⁻¹ * A.submatrix id g := by
    rw [submatrix_mul T⁻¹ A id id g Function.bijective_id]
    rfl
  apply complete (u := f)
  · rw [e]; exact nonsing_inv_mul T u
  intro g
  rw [e,det_mul]
  exact signMul (isUnit_nonsing_inv_det _ u) (h.all g)

theorem injective (e : IsUnit B.det) : Function.Injective B.mulVec := by
  intro x y eq
  have t := congrArg B⁻¹.mulVec eq
  simpa only [mulVec_mulVec,nonsing_inv_mul _ e,one_mulVec] using t

theorem liftProduct (B : Mat r r) (A : Mat r n) :
    liftA (B*A) = liftA B * liftA A := by
  ext i j
  simp [liftA,mul_apply]

theorem realInjective (e : IsUnit B.det) : Function.Injective (liftA B).mulVec := by
  have g : liftA B⁻¹ * liftA B = 1 := by
    rw [← liftProduct,nonsing_inv_mul _ e]
    ext i j
    simp [liftA,Matrix.one_apply]
  intro x y eq
  have t := congrArg (liftA B⁻¹).mulVec eq
  simpa only [mulVec_mulVec,g,one_mulVec] using t

theorem onIntegers (e : IsUnit B.det) (A : Mat r n) (x : Vec n) (y : Vec r) :
    (B*A) *ᵥ x = B *ᵥ y ↔ A *ᵥ x = y := by
  rw [← mulVec_mulVec]
  exact (injective e).eq_iff

theorem pointSet (e : IsUnit B.det) (A : Mat r n) (I : Fin n → Set ℤ) (y : Vec r) :
    Counting.points (B*A) I (B *ᵥ y) = Counting.points A I y := by
  ext x
  simp only [Counting.points,Set.mem_setOf_eq,onIntegers e]

theorem realSet (e : IsUnit B.det) (A : Mat r n) (I : Fin n → Set ℤ) (y : Vec r) :
    realFiber (B*A) I (B *ᵥ y) = realFiber A I y := by
  ext x
  simp only [realFiber,Set.mem_setOf_eq,liftProduct,← liftAction,← mulVec_mulVec,
    (realInjective e).eq_iff]

end Mass.UnimodularRows
