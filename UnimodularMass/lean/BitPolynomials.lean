import CentralBinomial
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits

def bit (p : ℝ) : ℝ[X] := 1 + C p * (X - 1)

theorem bitForm (p : ℝ) : bit p = C p * X + C (1-p) := by
  rw [bit,map_sub,map_one]
  ring

theorem bitValue (p x : ℝ) : (bit p).eval x = p*x + (1-p) := by
  simp [bitForm]

theorem bitCoeff (p : ℝ) (n k : ℕ) (h : k ≤ n) :
    ((bit p)^n).coeff k = (n.choose k : ℝ) * p^k * (1-p)^(n-k) := by
  rw [bitForm,add_pow,finsetSum_coeff]
  have e (m : ℕ) : ((C p*X)^m * C (1-p)^(n-m) * ((n.choose m):ℝ[X]) : ℝ[X]) =
      C ((n.choose m:ℝ) * p^m * (1-p)^(n-m)) * X^m := by
    rw [map_mul,map_mul,map_natCast,map_pow,map_pow,mul_pow]; ring
  simp_rw [e,coeff_C_mul_X_pow]
  rw [sum_ite_eq,if_pos (mem_range.mpr (by omega))]

theorem bitMean (a b : ℕ) (ne : 0 < a+b) :
    ((bit ((a:ℝ)/(a+b)))^(a+b)).coeff a = mass a b := by
  rw [bitCoeff _ _ _ (by omega),Nat.add_sub_cancel_left,mass]
  have p : 0 < (a:ℝ)+b := by exact_mod_cast ne
  rw [show 1-(a:ℝ)/(a+b) = b/(a+b:ℝ) by field_simp; ring,div_pow,div_pow,pow_add]
  ring

variable {ι : Type} [Fintype ι]

def bits (p : ι → ℝ) := ∏ i, bit (p i)

theorem continuousBits (k : ℕ) : Continuous (fun p : ι → ℝ => (bits p).coeff k) := by
  classical
  suffices e : ∀ S : Finset ι, ∀ j, Continuous (fun p : ι → ℝ =>
      (∏ i ∈ S, bit (p i)).coeff j) from e univ k
  intro S
  induction S using Finset.induction_on with
  | empty => intro j; exact continuous_const
  | @insert i S hi ih =>
    intro j
    simp only [bitForm] at ih
    simp only [prod_insert hi,bitForm,add_mul,mul_assoc,coeff_add,coeff_C_mul]
    refine Continuous.add ((continuous_apply i).mul ?_)
      ((continuous_const.sub (continuous_apply i)).mul (ih _))
    cases j with
    | zero => simp only [coeff_X_mul_zero]; exact continuous_const
    | succ j => simp only [coeff_X_mul]; exact ih j

/-- Modifying just two bits on a line of constant total probability makes
each coefficient affine in their product. -/
theorem twoChange (k : ℕ) (P : ℝ[X]) {a b c d : ℝ} (e : a+b = c+d) :
    (bit a * bit b * P).coeff k - (bit c * bit d * P).coeff k =
      (a*b-c*d) * (((X-1)^2*P).coeff k) := by
  have h : C a + C b = C c + C d := by rw [← map_add,e,map_add]
  have w : bit a * bit b * P - bit c * bit d * P = C (a*b-c*d) * ((X-1)^2*P) := by
    simp only [bit,map_sub,map_mul,show C b = C c + C d - C a by linear_combination h]
    ring
  rw [← coeff_sub,w,coeff_C_mul]

end Mass.Bits
