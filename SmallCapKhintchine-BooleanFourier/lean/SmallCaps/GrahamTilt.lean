import SmallCaps.GrahamMultiplier
import SmallCaps.TiltCube

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}

open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def upperTail (a : Vec n) (t : ℝ) := E (fun x => if t ≤ lin a x then (1:ℝ) else 0)
def bandWeight (t h v : ℝ) := (↑(t*h/π) : ℂ) * mult (2*t*h) (h*v)
def bandIntegral (a : Vec n) (t h : ℝ) :=
  2*(∫ v in (0:ℝ)..π/h, (bandWeight t h v * psi a t v).re)
def bandSample (t h y v : ℝ) := (exp (t*y-t^2/2):ℂ) * (bandWeight t h v * rot (v*(y-t)))

theorem band_cont (ht : 0 < t) (hh : 0 < h) : Continuous (bandWeight t h) := by
  exact continuous_const.mul ((mult_cont (by positivity : 0 < 2*t*h)).comp
    (continuous_const.mul continuous_id'))

theorem bandSample_cont (ht : 0 < t) (hh : 0 < h) (y : ℝ) : Continuous (bandSample t h y) := by
  have hc := band_cont ht hh
  unfold bandSample rot
  fun_prop

theorem bandSample_eq (t h y v : ℝ) :
    bandSample t h y v = (↑(exp (-(t^2/2))) * bandWeight t h v * rot (-(t*v))) *
      Complex.exp (ray t v * y) := by
  unfold bandSample rot ray
  rw [Complex.ofReal_exp,Complex.ofReal_exp]
  have e : (↑(t*y-t^2/2 : ℝ) : ℂ) + ↑(v*(y-t))*I =
      (↑(-(t^2/2) : ℝ) : ℂ) + ↑(-(t*v))*I + ((t:ℂ)+v*I)*y := by push_cast; ring
  calc
    _ = bandWeight t h v * Complex.exp (↑(t*y-t^2/2 : ℝ) + ↑(v*(y-t))*I) := by rw [Complex.exp_add]; ring
    _ = _ := by rw [e,Complex.exp_add,Complex.exp_add]; ring

theorem bandSample_sum (ha : normSq a = 1) (t h v : ℝ) :
    (∑ x, (bandSample t h (lin a x) v).re) =
      (2:ℝ)^n * exp (-deficit a t) * (bandWeight t h v * psi a t v).re := by
  have hs : (∑ x, bandSample t h (lin a x) v) =
      (2:ℂ)^n * ↑(exp (-deficit a t)) * (bandWeight t h v * psi a t v) := by
    simp_rw [bandSample_eq]
    rw [← mul_sum,cosh_prod,deficit_prod ha,Complex.ofReal_mul,psi]
    ring
  rw [← Complex.re_sum,hs,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

theorem bandSample_eval (t y : ℝ) (hh : 0 < h) :
    (∫ v in (0:ℝ)..π/h, (bandSample t h y v).re) =
      exp (t*y-t^2/2)*(t/π)*major (2*t*h) ((y-t)/(2*h)) := by
  have he (v : ℝ) : (bandSample t h y v).re = exp (t*y-t^2/2)*(t*h/π)*
      (mult (2*t*h) (h*v) * rot (2*((y-t)/(2*h))*(h*v))).re := by
    rw [show 2*((y-t)/(2*h))*(h*v) = v*(y-t) by field_simp,bandSample,bandWeight,
      mul_assoc (↑(t*h/π):ℂ),← mul_assoc,← Complex.ofReal_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [he]
  let f := fun u => (mult (2*t*h) u * rot (2*((y-t)/(2*h))*u)).re
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left f hh.ne',
    mul_zero,mul_div_cancel₀ _ hh.ne',smul_eq_mul]
  change _ * (h⁻¹ * major _ _) = _
  field_simp

theorem sample_ineq (ht : 0 < t) (hh : 0 < h) (y : ℝ) :
    let g := π*t*exp (t^2/2)*(if t ≤ y then (1:ℝ) else 0)
    let j := ∫ v in (0:ℝ)..π/h, (bandSample t h y v).re
    g ≤ j ∧ (numerator ((y-t)/(2*h)) = 0 → g = j) := by
  dsimp only
  rw [bandSample_eval t y hh]
  let p := exp (t*y-t^2/2)*(t/π)
  have hp : 0 < p := by unfold p; positivity
  have he : π*t*exp (t^2/2)*(if t ≤ y then (1:ℝ) else 0) =
      p*(π^2*target (2*t*h) ((y-t)/(2*h))) := by
    simp only [target,le_div_iff₀ (by positivity : 0 < 2*h),zero_mul,sub_nonneg]
    split
    · have he : exp (t*y-t^2/2)*exp (-(2*t*h)*((y-t)/(2*h))) = exp (t^2/2) := by
        rw [← exp_add]
        congr 1
        field_simp
        ring
      unfold p
      rw [← he]
      field_simp
    simp
  rw [he]
  have h := graham_vaaler (by positivity : 0 < 2*t*h) ((y-t)/(2*h))
  exact ⟨mul_le_mul_of_nonneg_left h.1 hp.le,fun hx => congrArg (p * ·) (h.2 hx)⟩

theorem band_integral_eq (ha : normSq a = 1) (ht : 0 < t) (hh : 0 < h) :
    2*E (fun x => ∫ v in (0:ℝ)..π/h, (bandSample t h (lin a x) v).re) =
      exp (-deficit a t)*bandIntegral a t h := by
  have hi (x : Cube n) (_ : x ∈ univ) :
      IntervalIntegrable (fun v => (bandSample t h (lin a x) v).re) volume 0 (π/h) :=
    (Complex.continuous_re.comp (bandSample_cont ht hh _)).intervalIntegrable _ _
  rw [E,← intervalIntegral.integral_finsetSum hi]
  simp_rw [bandSample_sum ha]
  rw [intervalIntegral.integral_const_mul,bandIntegral]
  field_simp

theorem spectral_tail (ha : normSq a = 1) (ht : 0 < t) (hh : 0 < h) :
    2*π*t*exp (t^2/2)*upperTail a t ≤ exp (-deficit a t)*bandIntegral a t h ∧
    ((∀ x, numerator ((lin a x-t)/(2*h)) = 0) →
      2*π*t*exp (t^2/2)*upperTail a t = exp (-deficit a t)*bandIntegral a t h) := by
  rw [← band_integral_eq ha ht hh,
    show 2*π*t*exp (t^2/2)*upperTail a t =
      2*(π*t*exp (t^2/2)*E (fun x => if t ≤ lin a x then (1:ℝ) else 0)) by unfold upperTail; ring,
    ← E_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (E_le fun x => (sample_ineq ht hh (lin a x)).1) (by norm_num)
  intro h₀
  congr 1
  apply congrArg E
  funext x
  exact (sample_ineq ht hh (lin a x)).2 (h₀ x)

end SmallCaps.GV

