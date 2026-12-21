import UpperDerivative
noncomputable section
open Finset Polynomial
open scoped Polynomial
namespace Mass.Stable

theorem regZero (k : ℕ) (P : ℂ[X]) :
    reg k 0 P = (k.factorial : ℂ)*P.coeff k := by
  simp only [reg,epsFactor,Complex.ofReal_zero,map_zero,zero_mul,zero_add,one_pow,mul_one,
    ← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,nsmul_eq_mul]

theorem regContinuous (k : ℕ) (P : ℂ[X]) : Continuous (fun t => reg k t P) := by
  have e (i : ℕ) (t : ℝ) :
      P*((C (t:ℂ)*X)^i*(1:ℂ[X])^(k-i)*(k.choose i:ℂ[X])) =
      C ((t:ℂ)^i)*(P*X^i*(k.choose i:ℂ[X])) := by
    rw [one_pow,mul_one,map_pow,mul_pow]
    ring
  simp only [reg,epsFactor,add_pow,Finset.mul_sum,e,iterate_derivative_sum,
    iterate_derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
  exact continuous_finsetSum _ fun i _ =>
    Continuous.mul (by fun_prop) (Polynomial.continuous _ |>.comp (by fun_prop))

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {S : Finset α} {D : α → ι → ℕ}
  {w : α → ℝ} {z : ι → ℂ}

theorem stableClean (hs : stable S D w) (hu : upper z) (j : ι) :
    clean (uni S D (fun x => (w x : ℂ)) z j) := by
  intro v hv
  rw [evalUni]
  apply hs
  intro i
  by_cases e : i = j
  · simpa [e] using hv
  · simpa [e] using hu i

theorem regUni (S : Finset α) (D : α → ι → ℕ) (w : α → ℂ) (z : ι → ℂ)
    (j : ι) (k : ℕ) (t : ℝ) :
    reg k t (uni S D w z j) =
      ∑ x ∈ S, w x * rest (D x) j z * reg k t (X^(D x j)) := by
  simp only [reg,uni,sum_mul,mul_assoc,iterate_derivative_sum,iterate_derivative_C_mul,
    eval_finsetSum,eval_mul,eval_C]
end Mass.Stable
