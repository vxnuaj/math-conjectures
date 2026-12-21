import EvenKhintchine.Expansion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace EK.Transition
open Real Set MeasureTheory
variable {p q x : ℝ}

def width (x : ℝ) := x^(-1/2:ℝ) + x^(2:ℝ)
def body (x : ℝ) := (1+x^2+x^4)*exp (-(x^2)/32)
def A0 (x : ℝ) := exp (-(x^2)/2)/12
def front (f : ℝ → ℝ) (p : ℝ) := ∫ x in Ioi (0:ℝ), x^(3-p)*f x
def A := front A0
def major := ∫ x in Ioi (0:ℝ), width x * body x

theorem pow_lip {s t : ℝ} (hx : 0 < x) :
    |x^s-x^t| ≤ |s-t| * (|log x| * max (x^s) (x^t)) := by
  rw [rpow_def_of_pos hx,rpow_def_of_pos hx]
  obtain ⟨z,hz,he⟩ := exp_between (log x * s) (log x * t)
  rw [he,← mul_sub,abs_mul,abs_mul,abs_of_pos (exp_pos _),mul_comm |log x|,mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
  exact (exp_le_exp.mpr hz.2).trans_eq (exp_monotone.map_max)

theorem width_le (hp : p ∈ Icc (2:ℝ) 3) (hx : 0 < x) :
    x^(3-p) ≤ width x ∧ |log x| * x^(3-p) ≤ 2 * width x := by
  have ha := rpow_pos_of_pos hx (-1/2)
  have hb := rpow_pos_of_pos hx 2
  unfold width
  rcases le_total 1 x with h|h
  · have h1 := rpow_le_rpow_of_exponent_le h (show 3-p ≤ 1 by linarith [hp.1])
    rw [rpow_one] at h1
    have h2 := log_le_sub_one_of_pos hx
    rw [abs_of_nonneg (log_nonneg h),rpow_two]
    constructor
    · nlinarith
    · exact (mul_le_mul (show log x ≤ x by linarith) h1
        (rpow_pos_of_pos hx (3-p)).le hx.le).trans (by
          rw [← sq]
          exact (le_add_of_nonneg_left ha.le).trans (le_mul_of_one_le_left
            (add_nonneg ha.le (sq_nonneg _)) (by norm_num)))
  have h1 := rpow_le_one_of_one_le_of_nonpos (show 1 ≤ x⁻¹ by
    rw [one_le_inv₀ hx];exact h) (show -(3-p) ≤ 0 by linarith [hp.2])
  rw [inv_rpow hx.le,rpow_neg hx.le,inv_inv] at h1
  have h2 := log_le_rpow_div (inv_nonneg.mpr hx.le) (by norm_num : (0:ℝ)<1/2)
  rw [log_inv,inv_rpow hx.le,← rpow_neg hx.le,neg_div'] at h2
  have h3 := rpow_le_rpow_of_exponent_ge hx h (show -1/2 ≤ 3-p by linarith [hp.2])
  rw [abs_of_nonpos (log_nonpos hx.le h)]
  exact ⟨by linarith,by linarith [mul_le_of_le_one_right (neg_nonneg.mpr (log_nonpos hx.le h)) h1]⟩

theorem width_diff (hp : p ∈ Icc (2:ℝ) 3) (hq : q ∈ Icc (2:ℝ) 3) (hx : 0 < x) :
    |x^(3-p)-x^(3-q)| ≤ |p-q| * (2 * width x) := by
  apply (pow_lip hx).trans
  rw [show 3-p-(3-q)=-(p-q) by ring,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases le_total (x^(3-p)) (x^(3-q)) with h|h
  · rw [max_eq_right h]; exact (width_le hq hx).2
  · rw [max_eq_left h]; exact (width_le hp hx).2

private theorem envelope_int {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x^s * body x) (Ioi 0) := by
  have h (t : ℝ) (ht : -1 < t) := integrableOn_rpow_mul_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 1/32) ht
  apply Integrable.congr (((h s hs).integrable.add
    (h (s+2) (by linarith)).integrable).add (h (s+4) (by linarith)).integrable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  have he : x^(4:ℝ) = x^4 := by norm_cast
  simp only [Pi.add_apply,rpow_add hx,he,rpow_two,body]
  ring_nf

theorem major_int : IntegrableOn (fun x => width x * body x) (Ioi 0) := by
  simp only [width,add_mul]
  exact (envelope_int (s:=-1/2) (by norm_num)).integrable.add
    (envelope_int (s:=2) (by norm_num)).integrable

theorem major_nn : 0 ≤ major := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  unfold width body
  positivity

variable {f : ℝ → ℝ} {C : ℝ}

theorem front_abs (hp : p ∈ Icc (2:ℝ) 3)
    (h : ∀ x : ℝ, 0 < x → |f x| ≤ C * body x) :
    ∀ x : ℝ, 0 < x → ‖x^(3-p) * f x‖ ≤ C * (width x * body x) := by
  intro x hx
  rw [norm_eq_abs,abs_mul,abs_of_pos (rpow_pos_of_pos hx _),mul_left_comm]
  exact mul_le_mul (width_le hp hx).1 (h x hx) (abs_nonneg _) (by unfold width;positivity)

theorem front_int (hp : p ∈ Icc (2:ℝ) 3) (hf : Measurable f)
    (h : ∀ x : ℝ, 0 < x → |f x| ≤ C * body x) :
    IntegrableOn (fun x : ℝ => x^(3-p)*f x) (Ioi 0) := by
  apply (major_int.integrable.const_mul C).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using front_abs hp h x hx

theorem front_bound (hp : p ∈ Icc (2:ℝ) 3)
    (h : ∀ x : ℝ, 0 < x → |f x| ≤ C * body x) : |front f p| ≤ C * major := by
  unfold front major
  rw [← norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (major_int.integrable.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using front_abs hp h x hx

theorem front_lip (hp : p ∈ Icc (2:ℝ) 3) (hq : q ∈ Icc (2:ℝ) 3)
    (hf : Measurable f) (h : ∀ x : ℝ, 0 < x → |f x| ≤ C * body x) :
    |front f p - front f q| ≤ (2*C*major) * |p-q| := by
  unfold front major
  rw [← integral_sub (front_int hp hf h) (front_int hq hf h),← norm_eq_abs,
    mul_right_comm (2*C),← integral_const_mul]
  apply norm_integral_le_of_norm_le (major_int.integrable.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change 0 < x at hx
  rw [← sub_mul,norm_eq_abs,abs_mul]
  refine (mul_le_mul (width_diff hp hq hx) (h x hx) (abs_nonneg _) (by unfold width;positivity)).trans ?_
  exact le_of_eq (by ring)

theorem A0_le (x : ℝ) : |A0 x| ≤ 1 * body x := by
  unfold A0 body
  rw [abs_of_pos (by positivity : 0 < exp (-(x^2)/2)/12)]
  have hh := exp_le_exp.mpr (show -(x^2)/2 ≤ -(x^2)/32 by nlinarith)
  linarith [mul_nonneg (sq_nonneg x) (exp_pos (-(x^2)/32)).le,
    mul_nonneg (show 0 ≤ x^4 by positivity) (exp_pos (-(x^2)/32)).le,exp_pos (-(x^2)/2)]

theorem A0_int (hp : p ∈ Icc (2:ℝ) 3) :
    IntegrableOn (fun x : ℝ => x^(3-p)*A0 x) (Ioi 0) :=
  front_int hp (by unfold A0;fun_prop) (fun _ _ => A0_le _)

theorem A_pos (hp : p ∈ Icc (2:ℝ) 3) : 0 < A p := by
  have hs : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun x : ℝ => x^(3-p)*A0 x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    change 0 ≤ x^(3-p)*A0 x
    unfold A0
    positivity
  apply (integral_pos_iff_support_of_nonneg_ae hs (A0_int hp)).mpr
  rw [Measure.restrict_apply (by unfold A0;measurability)]
  apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi))
  apply measure_mono
  intro x hx
  change 0 < x at hx
  exact ⟨(show 0 < x^(3-p)*A0 x by unfold A0; positivity).ne',hx⟩

theorem A_three : A 3 = √(2*π)/24 := by
  have h0 : (fun x : ℝ => x^((3:ℝ)-3)*A0 x) = fun x : ℝ => exp (-(1/2)*x^2)/12 := by
    ext x;rw [sub_self,rpow_zero,one_mul,A0];ring_nf
  unfold A front
  rw [h0,integral_div,integral_gaussian_Ioi,show π / (1/2) = 2*π by ring]
  ring

theorem A_lip (hp : p ∈ Icc (2:ℝ) 3) (hq : q ∈ Icc (2:ℝ) 3) :
    |A p-A q| ≤ 2*major*|p-q| := by
  simpa only [A,mul_one] using front_lip hp hq (f:=A0) (by unfold A0;fun_prop) (fun _ _ => A0_le _)
end EK.Transition
