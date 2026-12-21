import EvenKhintchine.Product

noncomputable section
namespace EK.Transition
open Real Finset
variable {m n : ℕ} {u v : ℝ}

theorem cf_abs (a : Fin n → ℝ) (x : ℝ) : |cf a x| ≤ 1 := by
  rw [cf,abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _

theorem cf_diff (a : Fin n → ℝ) (x y : ℝ) :
    |cf a x - cf a y| ≤ |x-y| * (|x|+|y|) * mass a := by
  have hh (i : Fin n) :
      |cos (a i*x) - cos (a i*y)| ≤ |x-y| * (|x|+|y|) * a i^2 := by
    rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num))
      abs_sin_le_abs (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_add,← mul_sub,abs_div,abs_div,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht := mul_le_mul_of_nonneg_left (abs_add_le x y)
      (show 0 ≤ |x-y| * |a i| ^ 2 by positivity)
    have hx : 0 ≤ |x-y| * (|x|+|y|) * |a i|^2 := by positivity
    rw [← sq_abs (a i)]
    linarith only [ht,hx]
  unfold cf mass
  rw [mul_sum]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hq : |∏ j ∈ s, cos (a j*y)| ≤ 1 := by
      rw [abs_prod];exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _
    rw [show cos (a i*x)*(∏ j ∈ s, cos (a j*x)) - cos (a i*y)*(∏ j ∈ s, cos (a j*y)) =
      (cos (a i*x)-cos (a i*y))*(∏ j ∈ s, cos (a j*y)) +
      cos (a i*x)*((∏ j ∈ s, cos (a j*x))-(∏ j ∈ s, cos (a j*y))) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hq).trans (hh i))
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ih)

private theorem cf_pair (a : Fin n → ℝ) (x : ℝ) :
    |1 - cf a x| ≤ mass a * x^2/2 ∧
    |cf a x - 1 + mass a * x^2/2| ≤ (mass a * x^2)^2 := by
  have h0 (z : ℝ) : |1-cos z| ≤ z^2/2 :=
    abs_le.mpr ⟨by linarith [cos_le_one z,sq_nonneg z],by
      linarith [one_sub_sq_div_two_le_cos (x:=z)]⟩
  have h1 (z : ℝ) : |cos z - 1 + z^2/2| ≤ (z^2)^2 := by
    rcases le_total |z| 1 with h|h
    · have hh := cos_bound h
      rw [show |z|^4=(|z|^2)^2 by ring,sq_abs] at hh
      refine abs_le.mpr ⟨?_,?_⟩ <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg (z^2)]
    · have hs : 1 ≤ z^2 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ zero_le_one h 2
      exact abs_le.mpr ⟨by nlinarith [one_sub_sq_div_two_le_cos (x:=z)],by nlinarith [cos_le_one z]⟩
  unfold cf mass
  rw [sum_mul]
  simp only [← mul_pow]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    let b := a i*x
    let r := ∑ j ∈ s,(a j*x)^2
    let Q := ∏ j ∈ s,cos (a j*x)
    have hr : 0 ≤ r := by unfold r;positivity
    have ha : |1-Q| ≤ r/2 := ih.1
    have hb : |Q-1+r/2| ≤ r^2 := ih.2
    change |1-cos b*Q| ≤ (b^2+r)/2 ∧ |cos b*Q-1+(b^2+r)/2| ≤ (b^2+r)^2
    constructor
    · rw [show 1-cos b*Q = 1-cos b + cos b*(1-Q) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      linarith only [h0 b,(mul_le_of_le_one_left (abs_nonneg (1-Q)) (abs_cos_le_one b)).trans ha]
    · rw [show cos b*Q-1+(b^2+r)/2 = (cos b-1+b^2/2) + (Q-1+r/2) + (1-cos b)*(1-Q) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith only [h1 b,hb,abs_add_le (cos b-1+b^2/2) (Q-1+r/2),
        mul_le_mul (h0 b) ha (abs_nonneg _) (by positivity),mul_nonneg (sq_nonneg b) hr]

theorem cf_small (a : Fin n → ℝ) (x : ℝ) :
    |1 - cf a x| ≤ mass a * x^2/2 := (cf_pair a x).1

theorem cf_quadratic (a : Fin n → ℝ) (x : ℝ) :
    |cf a x - 1 + mass a * x^2/2| ≤ (mass a * x^2)^2 := (cf_pair a x).2

/-- The reference has m ones and an optional inactive coordinate.
The balance identity is exactly the fixed second moment constraint. -/
structure Pattern (m : ℕ) where
  d : Fin m → ℝ
  e : ℝ
  balance : (∑ i,d i) = -(mass d + e^2)/2

namespace Pattern
variable (a : Pattern m)

def w := mass a.d + a.e^2
def C := quartic a.d - 2*a.e^2 + a.e^4
def off : Fin (m+1) → ℝ := Fin.cons a.e a.d
def P (u : ℝ) := cos (a.e*u) * ∏ i, cos ((1+a.d i)*u)

theorem w_off : mass a.off = a.w := by simp [off,mass,Fin.sum_univ_succ,w,add_comm]

theorem w_nn : 0 ≤ a.w := by rw [← a.w_off]; unfold mass; positivity

theorem w_d : mass a.d ≤ a.w := le_add_of_nonneg_right (sq_nonneg _)

theorem w_e : a.e^2 ≤ a.w := le_add_of_nonneg_left (by unfold mass; positivity)

theorem w_i (i : Fin m) : a.d i^2 ≤ a.w :=
  (single_le_sum (f:=fun j => a.d j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans a.w_d

theorem C_lower : -2 * a.w ≤ a.C := by
  have h : 0 ≤ quartic a.d := by unfold quartic; positivity
  unfold C; linarith [a.w_e,pow_nonneg (sq_nonneg a.e) 2]

theorem active : a.e^2 + (∑ i,(1+a.d i)^2) = (m:ℝ) := by
  have h := a.balance
  unfold mass at h
  simp only [add_sq,one_pow, mul_one, sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [h]

theorem fourth : (∑ i,(1+a.d i)^4) + a.e^4 - (m:ℝ) = a.C := by
  have h : (∑ i,(1+a.d i)^4) = (m:ℝ) + 4*(∑ i,a.d i) + 2*mass a.d + quartic a.d := by
    rw [show (m:ℝ) = ∑ _i : Fin m,(1:ℝ) by simp, mul_sum,mass,mul_sum,quartic,
      ← sum_add_distrib, ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h,a.balance,C]
  ring

theorem C_upper {B : ℝ} (h : a.w ≤ B) : a.C ≤ (8+2*B)*a.w := by
  have hq : quartic a.d ≤ (8+2*B)*mass a.d := by
    rw [quartic,mass,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm (8+_)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [a.w_i i,sq_nonneg (2-a.d i)])
      (sq_nonneg _)
  unfold C w
  linarith only [hq,mul_le_mul_of_nonneg_right (a.w_e.trans h) (sq_nonneg a.e),
    sq_nonneg a.e,pow_nonneg (sq_nonneg a.e) 2]

theorem C_abs {B : ℝ} (h : a.w ≤ B) : |a.C| ≤ (8+2*B)*a.w := by
  exact abs_le.mpr ⟨by nlinarith [a.C_lower,a.w_nn],a.C_upper h⟩

theorem P_abs (x : ℝ) : |a.P x| ≤ 1 := by
  rw [P,abs_mul,abs_prod]
  exact mul_le_one₀ (abs_cos_le_one _) (by positivity)
    (prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _)

theorem P_cont : Continuous a.P := by unfold P;fun_prop

theorem lobe (hm : 0 < m) (k : ℕ) (hv : |v| ≤ π/2) (hu : u = v + k*π) :
    |a.P u - ((-1:ℝ)^k)^m * cos v^m * cf a.off u| ≤
      |v| * ((|u|/2 + 4*u^2)*a.w * exp (-((m:ℝ)-2)*v^2/16 + u^2*a.w/2)) := by
  let z (i : Fin m) := a.d i * u
  have hh := product_decouple hm hv z
  have hz : mass z = u^2*mass a.d := by simp only [mass,z,mul_pow,mul_sum,mul_comm]
  have hs : |∑ i,z i| = a.w/2 * |u| := by
    simp only [z,← sum_mul,a.balance,abs_mul,abs_div,abs_neg,
      abs_of_nonneg (show 0 ≤ mass a.d + a.e^2 from a.w_nn),abs_of_pos (by norm_num : (0:ℝ)<2),w]
  have hf : a.P u = ((-1:ℝ)^k)^m * cos (a.e*u) * (∏ i,cos (v+z i)) := by
    have he (i : Fin m) : cos ((1+a.d i)*u) = (-1:ℝ)^k * cos (v+z i) := by
      rw [show (1+a.d i)*u = v+z i+k*π by unfold z; linarith only [hu],
        cos_add_nat_mul_pi]
    simp only [P,he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  have hg : cf a.off u = cos (a.e*u) * ∏ i,cos (z i) := by simp [cf,off,Fin.prod_univ_succ,z]
  rw [hf,hg,show ((-1:ℝ)^k)^m*cos v^m * (cos (a.e*u)*(∏ i,cos (z i))) =
    ((-1:ℝ)^k)^m * cos (a.e*u) * (cos v^m * (∏ i,cos (z i))) by ring,
    ← mul_sub, abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_pow,one_mul]
  refine ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans hh).trans ?_
  rw [hs,hz]
  have hq := mul_le_mul_of_nonneg_left a.w_d (sq_nonneg u)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul (by linarith only [hq]) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
    (mul_nonneg (by positivity) a.w_nn)
end Pattern
end EK.Transition
