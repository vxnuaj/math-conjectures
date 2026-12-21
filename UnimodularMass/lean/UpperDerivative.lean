import StableForms
noncomputable section
open Finset Polynomial
open scoped Polynomial
namespace Mass.Stable

def clean (P : ℂ[X]) := ∀ z : ℂ, 0 < z.im → P.eval z ≠ 0

theorem cleanNe {P : ℂ[X]} (hp : clean P) : P ≠ 0 := by
  intro h
  exact hp Complex.I (by simp) (by rw [h,eval_zero])

theorem cleanDerivative {P : ℂ[X]} (hp : clean P) (d : 0 < P.natDegree) :
    clean (derivative P) := by
  have r : P.rootSet ℂ ⊆ {z : ℂ | Complex.imLm z ≤ 0} := by
    intro z hz
    exact le_of_not_gt fun h => hp z h (mem_rootSet.mp hz).2
  intro z hz e
  have h : z ∈ (derivative P).rootSet ℂ :=
    mem_rootSet.mpr ⟨derivative_ne_zero.mpr d.ne',e⟩
  have m := rootSet_derivative_subset_convexHull_rootSet
    (natDegree_pos_iff_degree_pos.mp d) h
  exact hz.not_ge (convexHull_min r (convex_halfSpace_le Complex.imLm.isLinear 0) m)

theorem cleanIterate {P : ℂ[X]} (hp : clean P) {k : ℕ} (le : k ≤ P.natDegree) :
    clean (derivative^[k] P) := by
  induction k generalizing P with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (cleanDerivative hp (by omega)) (by rw [natDegree_derivative]; omega)

def epsFactor (k : ℕ) (t : ℝ) : ℂ[X] := (C (t:ℂ)*X+1)^k

def reg (k : ℕ) (t : ℝ) (P : ℂ[X]) : ℂ :=
  (derivative^[k] (P * epsFactor k t)).eval (t * Complex.I)

theorem regNonzero (k : ℕ) {t : ℝ} (ht : 0 < t) {P : ℂ[X]} (hp : clean P) :
    reg k t P ≠ 0 := by
  have e : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have a : clean (epsFactor k t) := by
    intro z hz
    rw [epsFactor,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X]
    apply pow_ne_zero
    intro bad
    have c := congrArg Complex.im bad
    simp [Complex.mul_im] at c
    exact c.elim ht.ne' hz.ne'
  have v : clean (P*epsFactor k t) := by
    intro z hz
    rw [eval_mul]
    exact mul_ne_zero (hp z hz) (a z hz)
  have d : k ≤ (P * epsFactor k t).natDegree := by
    rw [natDegree_mul (cleanNe hp) (cleanNe a),epsFactor,add_comm (C _ * X),
      natDegree_pow,natDegree_add_eq_right_of_natDegree_lt (by
        rw [natDegree_one,natDegree_C_mul e,natDegree_X]; decide),
      natDegree_C_mul e,natDegree_X,mul_one]
    omega
  exact cleanIterate v d _ (by simpa using ht)
end Mass.Stable
