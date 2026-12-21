import BasisTransfer
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.UnimodularRows
open Discrete Counting Rays
variable {n r : ℕ} {A : Mat r n} {I : Fin n → Set ℤ} {b : Vec r} {z : Param n}
    {P : Fin n → Law} {f : Fin r → Fin n}

theorem changeConstraint {B : Mat r r} (e : IsUnit B.det) (A : Mat r n)
    (I : Fin n → Set ℤ) (b : Vec r) (z : Param n) :
    constrained (B*A) I (B *ᵥ b) z = constrained A I b z := by
  ext q
  simp only [constrained,Set.mem_inter_iff,Set.mem_setOf_eq,ne_eq,onIntegers e]

theorem prescribedMean (h : UnimodularRows A)
    (u : IsUnit (A.submatrix id f).det) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (hz : z ∈ realFiber A I b) :
    ∃ (P : Fin n → Law) (q : Vec n → ℝ), means P = z ∧ joint P ∈ fixed I z ∧
      IsMaxOn entropy (fixed I z) (joint P) ∧ q ∈ constrained A I b z ∧
      IsMaxOn entropy (constrained A I b z) q ∧
      entropy (joint P) - log (S ((A.submatrix id f)⁻¹ * A) P).det/2 - r * log constant/2 ≤ entropy q ∧
      entropy q ≤ entropy (joint P) - log (S ((A.submatrix id f)⁻¹ * A) P).det/2 + r * log 2 := by
  have e := isUnit_nonsing_inv_det _ u
  have t := Rays.prescribedMean (h.normalize u) box (b := (A.submatrix id f)⁻¹ *ᵥ b)
    (z := z) (by rwa [pointSet e]) (by rwa [realSet e])
  rwa [changeConstraint e] at t

theorem optimum (h : UnimodularRows A)
    (u : IsUnit (A.submatrix id f).det) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    (∃! z, z ∈ realFiber A I b ∧ IsMaxOn (value I) (realFiber A I b) z) ∧
    ∀ z ∈ realFiber A I b, IsMaxOn (value I) (realFiber A I b) z →
    ∃ P : Fin n → Law, means P = z ∧ joint P ∈ fixed I z ∧
      IsMaxOn entropy (fixed I z) (joint P) ∧ entropy (joint P) = value I z ∧
      (∀ x ∈ points A I b, joint P x = exp (-value I z)) ∧
      1 / (√constant)^r * (exp (value I z) / √(S ((A.submatrix id f)⁻¹ * A) P).det) ≤ ((points A I b).ncard:ℝ) ∧
      ((points A I b).ncard:ℝ) ≤ 2^r * (exp (value I z) / √(S ((A.submatrix id f)⁻¹ * A) P).det) := by
  have e := isUnit_nonsing_inv_det _ u
  have t := Rays.optimum (h.normalize u) box (b := (A.submatrix id f)⁻¹ *ᵥ b)
    (by rwa [pointSet e]) (by rwa [pointSet e])
  rwa [pointSet e,realSet e] at t

theorem anyOptimum (h : UnimodularRows A)
    (u : IsUnit (A.submatrix id f).det) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty)
    (hz : z ∈ realFiber A I b) (mz : IsMaxOn (value I) (realFiber A I b) z)
    (hp : joint P ∈ fixed I z) (mx : IsMaxOn entropy (fixed I z) (joint P)) :
    (∀ x ∈ points A I b, joint P x = exp (-value I z)) ∧
    1 / (√constant)^r * (exp (value I z) / √(S ((A.submatrix id f)⁻¹ * A) P).det) ≤ ((points A I b).ncard:ℝ) ∧
    ((points A I b).ncard:ℝ) ≤ 2^r * (exp (value I z) / √(S ((A.submatrix id f)⁻¹ * A) P).det) := by
  have e := isUnit_nonsing_inv_det _ u
  have t := Rays.anyOptimum (h.normalize u) box (b := (A.submatrix id f)⁻¹ *ᵥ b)
    (z := z) (by rwa [pointSet e]) (by rwa [pointSet e]) (by rwa [realSet e])
    (by rwa [realSet e]) hp mx
  rwa [pointSet e] at t

end Mass.UnimodularRows
