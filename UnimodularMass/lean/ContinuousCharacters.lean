import TailEstimate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Finset Matrix Real
open scoped Matrix ComplexConjugate
namespace Mass.Circle

def wave (j : ℤ) (t : ℝ) : ℂ := Complex.exp (j * (2 * π * Complex.I) * t)

def cf (p : Law) (t : ℝ) : ℂ := ∑' j : ℤ, (p.p j : ℂ) * wave j t

theorem ortho (j : ℤ) : (∫ t in (0:ℝ)..1, wave j t) = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [hj,wave]
  have c : (j : ℂ) * (2 * π * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hj) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) Complex.I_ne_zero)
  simp only [wave,integral_exp_mul_complex c,Complex.ofReal_one,Complex.ofReal_zero,
    mul_zero,mul_one,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_zero,sub_self,zero_div,
    if_neg hj]

theorem conjCF {p : Law} (h : p.finite) (t : ℝ) : cf p (-t) = conj (cf p t) := by
  obtain ⟨l,u,_,z⟩ := Law.endpoints h
  have e (s : ℝ) : cf p s = ∑ j ∈ Icc l u, (p.p j : ℂ) * wave j s :=
    tsum_eq_sum fun j hj => by simp [z j hj]
  simp only [e,wave,map_sum,map_mul,Complex.conj_ofReal,← Complex.exp_conj,map_ofNat,
    map_intCast,Complex.conj_I,Complex.ofReal_neg,mul_neg,neg_mul]

variable {n : ℕ} {p : Fin n → Law} {l u : Vec n}

theorem cfSum (h : SupportBox p l u) (i : Fin n) (t : ℝ) :
    cf (p i) t = ∑ k ∈ Icc (l i) (u i), ((p i).p k : ℂ) * wave k t :=
  tsum_eq_sum fun k hk => by simp only [h.outside i k hk,Complex.ofReal_zero,zero_mul]

theorem continuousCF (h : SupportBox p l u) (i : Fin n) : Continuous (cf (p i)) := by
  rw [funext (cfSum h i)]
  exact continuous_finsetSum _ (fun _ _ => by unfold wave; fun_prop)

theorem normCF (h : SupportBox p l u) (i : Fin n) (t : ℝ) : ‖cf (p i) t‖ ≤ 1 := by
  rw [cfSum h i]
  refine (norm_sum_le _ _).trans ?_
  rw [← h.coord i]
  apply sum_le_sum
  intro j _
  simp [wave, Complex.norm_exp, abs_of_nonneg ((p i).nonneg j)]

theorem waveProd (A : Mat 1 n) (x : Vec n) (t : ℝ) :
    wave ((A *ᵥ x) 0) t = ∏ i, wave (x i) (↑(A 0 i)*t) := by
  simp only [wave,mulVec,dotProduct,Complex.ofReal_mul,Complex.ofReal_intCast,
    Int.cast_sum, Int.cast_mul,sum_mul,Complex.exp_sum]
  exact prod_congr rfl fun i _ => by ring_nf

theorem inversion (h : SupportBox p l u) (A : Mat 1 n) :
    (∫ t in (0:ℝ)..1, ∏ i, cf (p i) (↑(A 0 i)*t)) = (mass A p 0 : ℂ) := by
  have ht (t : ℝ) : ∏ i, cf (p i) (↑(A 0 i)*t) =
      ∑ x ∈ Icc l u, (joint p x : ℂ) * wave ((A *ᵥ x) 0) t := by
    simp only [cfSum h]
    rw [prod_univ_sum (fun i => Icc (l i) (u i))
      (fun i k => ((p i).p k : ℂ) * wave k (↑(A 0 i)*t))]
    simp only [waveProd,joint,Complex.ofReal_prod,prod_mul_distrib]
    rfl
  simp_rw [ht]
  rw [intervalIntegral.integral_finsetSum (fun x _ =>
    Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _), h.event,count,fiber,
    sum_filter,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  have he : (A *ᵥ x) 0 = 0 ↔ A *ᵥ x = 0 := by
    exact ⟨fun e => funext fun i => by rw [Subsingleton.elim i 0]; exact e,
      fun e => congrFun e 0⟩
  rw [intervalIntegral.integral_const_mul,ortho]
  by_cases hy : A *ᵥ x = 0 <;> simp [he,hy,joint,wt]
end Mass.Circle
