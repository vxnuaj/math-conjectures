import SmallCaps.Effective
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace SmallCaps
open Real Filter Topology MeasureTheory Set

/-! A regular form of the sine integral in odd-contact interpolation.
The value of the raw integrand at the endpoints is immaterial. -/

def sineWave (y t : ℝ) := (π - t) / sin t * sin (y*t)
def sineIntegral (y : ℝ) := ∫ t in (0:ℝ)..π, sineWave y t

def waveExt (y t : ℝ) :=
  2*y*sinc (y*t) / (sinc (t/2)*sinc ((π-t)/2))

theorem sinc_positive {x : ℝ} (hx : 0 ≤ x) (hx' : x < π) : 0 < sinc x := by
  rcases hx.eq_or_lt with rfl|hp
  · simp
  rw [sinc_of_ne_zero hp.ne']
  exact div_pos (sin_pos_of_pos_of_lt_pi hp hx') hp

theorem waveExt_cont (y : ℝ) : ContinuousOn (waveExt y) (Icc 0 π) := by
  apply ContinuousOn.div
  · exact (continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id'))).continuousOn
  · exact ((continuous_sinc.comp (continuous_id'.div_const _)).mul
      (continuous_sinc.comp ((continuous_const.sub continuous_id').div_const _))).continuousOn
  intro t ht
  obtain ⟨hl,hu⟩ := ht
  exact (mul_pos (sinc_positive (by linarith) (by linarith [pi_pos]))
    (sinc_positive (by linarith) (by linarith [pi_pos]))).ne'

theorem waveExt_eq (y : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    waveExt y t = sineWave y t := by
  obtain ⟨hl,hu⟩ := ht
  by_cases h : y = 0
  · simp [h,waveExt,sineWave]
  have h₁ := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (show t/2 < π by linarith)
  have h₂ := cos_pos_of_mem_Ioo (show t/2 ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
  rw [waveExt, sinc_of_ne_zero (mul_ne_zero h hl.ne'), sinc_of_ne_zero (by linarith : t/2 ≠ 0),
    sinc_of_ne_zero (by linarith : (π-t)/2 ≠ 0), sub_div, sin_pi_div_two_sub, sineWave]
  have he : sin t = 2*sin (t/2)*cos (t/2) := by rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [he]
  have ht' : π/2-t/2 ≠ 0 := by linarith
  field_simp

theorem sineWave_integrable (y : ℝ) : IntervalIntegrable (sineWave y) volume 0 π := by
  apply IntervalIntegrable.congr_uIoo (f := waveExt y)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le pi_pos.le]
    exact waveExt_cont y
  rw [uIoo_of_lt pi_pos]
  exact fun _ ht => waveExt_eq y ht

theorem tent_cos {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..π, (π-t)*cos (a*t)) = (1-cos (a*π))/a^2 := by
  let f := fun t : ℝ => (π-t)*sin (a*t)/a-cos (a*t)/a^2
  have hd (t : ℝ) : HasDerivAt f ((π-t)*cos (a*t)) t := by
    have h := (hasDerivAt_id' t).const_mul a
    have e := ((((hasDerivAt_id' t).const_sub π).mul h.sin).div_const a).sub
      (h.cos.div_const (a^2))
    convert e using 1 <;> try rfl
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f]
  ring

theorem sine_step {y : ℝ} (hy : 0 ≤ y) :
    sineIntegral (y+2) - sineIntegral y = 2*(1+cos (π*y))/(y+1)^2 := by
  rw [sineIntegral,sineIntegral,← intervalIntegral.integral_sub
    (sineWave_integrable _) (sineWave_integrable _)]
  have he : ∀ t ∈ Ioo (0:ℝ) π, sineWave (y+2) t - sineWave y t =
      2 * ((π-t)*cos ((y+1)*t)) := by
    intro t ht
    have hp := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rw [sineWave,sineWave,← mul_sub,sin_sub_sin,
      show ((y+2)*t-y*t)/2=t by ring,show ((y+2)*t+y*t)/2=(y+1)*t by ring]
    field_simp
  rw [intervalIntegral.integral_congr_Ioo_of_le pi_pos.le (fun t ht => he t ht),
    intervalIntegral.integral_const_mul,tent_cos (by linarith : 0 < y+1),
    add_mul,one_mul,cos_add_pi,mul_comm y π]
  ring

theorem sine_one : sineIntegral 1 = π^2/2 := by
  have he : ∀ t ∈ Ioo (0:ℝ) π, sineWave 1 t = π-t := by
    intro t ht
    rw [sineWave,one_mul,div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
  rw [sineIntegral,intervalIntegral.integral_congr_Ioo_of_le pi_pos.le (fun t ht => he t ht),
    intervalIntegral.integral_sub (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  simp
  ring


theorem high_cos_limit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 π))
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun n => ∫ t in (0:ℝ)..π, f t * cos (v n*t)) atTop (𝓝 0) := by
  let F := (Ioc (0:ℝ) π).indicator (fun t => (f t : ℂ))
  have ht := (Real.tendsto_integral_exp_smul_cocompact F).comp
    ((hv.atTop_div_const (by positivity : (0:ℝ)<2*π)).mono_right atTop_le_cocompact)
  have h := (Complex.continuous_re.tendsto _).comp ht
  change Tendsto _ _ (𝓝 (0:ℝ)) at h
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  let g := fun t : ℝ => Complex.exp ((↑(-(v n*t)):ℂ)*Complex.I) * (f t : ℂ)
  have hi : IntegrableOn g (Ioc 0 π) := by
    suffices ContinuousOn g (Icc 0 π) from this.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact ContinuousOn.mul (by fun_prop) (Complex.continuous_ofReal.comp_continuousOn hf)
  have e (t : ℝ) : fourierChar (-(t*(v n/(2*π)))) • F t = (Ioc 0 π).indicator g t := by
    rw [Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,
      show 2*π* -(t*(v n/(2*π))) = -(v n*t) by field_simp]
    exact (Set.indicator_mul_right _ (fun t => Complex.exp (↑(-(v n*t)) * Complex.I))
      (fun t => (f t:ℂ))).symm
  simp only [Function.comp_apply,e,integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le pi_pos.le]
  change RCLike.re (∫ t in Ioc 0 π, g t) = _
  rw [← integral_re hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (g t).re = _
    simp only [g,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,cos_neg]
    exact mul_comm _ _

theorem cos_step_pi (y : ℝ) (n : ℕ) : cos (π*(y+2*n)) = cos (π*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show π*(y+2*((n:ℝ)+1)) = π*(y+2*n)+2*π by ring,cos_add_two_pi,ih]

theorem sine_odd (n : ℕ) : sineIntegral (1+2*n) = π^2/2 := by
  induction n with
  | zero => simpa using sine_one
  | succ n ih =>
    have e := sine_step (show (0:ℝ) ≤ 1+2*n by positivity)
    rw [cos_step_pi,mul_one,cos_pi,ih] at e
    norm_num at e
    push_cast
    rw [show (1:ℝ)+2*((n:ℝ)+1)=1+2*n+2 by ring]
    linarith

theorem sine_limit (y : ℝ) :
    Tendsto (fun n : ℕ => sineIntegral (y+2*n)) atTop (𝓝 (π^2/2)) := by
  let v (n : ℕ) := (y+1)/2 + 2*n
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h := high_cos_limit (continuousOn_const (c := (2:ℝ)) |>.mul
    (waveExt_cont ((y-1)/2))) ht
  have he := h.add (tendsto_const_nhds (x := π^2/2))
  rw [zero_add] at he
  refine he.congr' (Eventually.of_forall ?_)
  intro n
  rw [← sine_odd n, ← eq_sub_iff_add_eq]
  simp only [sineIntegral]
  rw [
    ← intervalIntegral.integral_sub (sineWave_integrable _) (sineWave_integrable _)]
  apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
  intro t hti
  simp only [Pi.mul_apply]
  rw [waveExt_eq _ hti,sineWave,sineWave,sineWave,← mul_sub,sin_sub_sin,
    show ((y+2*n)*t-(1+2*n)*t)/2=(y-1)/2*t by ring,
    show ((y+2*n)*t+(1+2*n)*t)/2=v n*t by unfold v; ring]
  ring


def sineTail (x : ℝ) := 1/x - 1/(3*x*(x+1)^2)

theorem sineTail_step {x : ℝ} (hx : 0 < x) :
    2/(x+1)^2 + sineTail (x+2) ≤ sineTail x := by
  unfold sineTail
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem sine_bound {y : ℝ} (hy : 0 < y) :
    π^2/2 ≤ sineIntegral y + sineTail y * (1+cos (π*y)) := by
  let x (n : ℕ) := y+2*n
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hT : Tendsto (fun n => sineTail (x n)) atTop (𝓝 0) := by
    have h₁ := hx.const_div_atTop 1
    have h₂ := (tendsto_atTop_add_const_right _ (1:ℝ) hx).const_div_atTop 1
    have h := h₁.sub (((h₁.mul h₂).mul h₂).div_const 3)
    simp only [mul_zero,zero_div,sub_zero] at h
    convert h using 1
    funext n
    dsimp [sineTail]
    have hx' : 0 < x n := by unfold x; positivity
    field_simp
  let F (n : ℕ) := sineIntegral (x n) + sineTail (x n)*(1+cos (π*y))
  have hl : Tendsto F atTop (𝓝 (π^2/2)) := by
    simpa only [zero_mul,add_zero] using (sine_limit y).add (hT.mul_const (1+cos (π*y)))
  have hm : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n
    have hp : 0 < x n := by unfold x; positivity
    have e := sine_step hp.le
    rw [show cos (π*x n) = cos (π*y) from cos_step_pi y n,mul_comm 2,mul_div_assoc] at e
    have h := mul_le_mul_of_nonneg_right (sineTail_step hp)
      (show 0 ≤ 1+cos (π*y) by linarith [neg_one_le_cos (π*y)])
    unfold F
    rw [show x (n+1)=x n+2 by unfold x; push_cast; ring]
    linarith only [h,e]
  simpa [F,x] using hm.le_of_tendsto hl 0

/-- Interpolation with odd contact points, in sine-integral form. -/
def oddMajor (y : ℝ) := (2/π^2)*(1+cos (π*y)+y*sineIntegral y)

theorem oddMajor_neg (y : ℝ) : oddMajor (-y) = oddMajor y := by
  have h (t : ℝ) : sineWave (-y) t = -sineWave y t := by simp [sineWave]
  simp [oddMajor,sineIntegral,h]

theorem oddMajor_bound (y : ℝ) :
    (2/(3*π^2))*(1+cos (π*y))/(1+|y|)^2 ≤ oddMajor y - |y| := by
  suffices ∀ x : ℝ, 0 ≤ x → (2/(3*π^2))*(1+cos (π*x))/(1+x)^2 ≤ oddMajor x - x by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact this _ hy
    rw [abs_of_nonpos hy]
    simpa only [oddMajor_neg,mul_neg,cos_neg] using this (-y) (neg_nonneg.mpr hy)
  intro x hx
  rcases hx.eq_or_lt with rfl|hp
  · simp [oddMajor]
    field_simp
    norm_num
  have h := sine_bound hp
  unfold sineTail at h
  rw [add_comm x 1] at h
  unfold oddMajor
  field_simp at h ⊢
  linarith only [h]

theorem oddMajor_ge (y : ℝ) : |y| ≤ oddMajor y := by
  have h : 0 ≤ 1 + cos (π*y) := by linarith [neg_one_le_cos (π*y)]
  apply sub_nonneg.mp
  exact le_trans (by positivity) (oddMajor_bound y)

theorem oddMajor_contact (n : ℕ) : oddMajor (1+2*n) = 1+2*n := by
  rw [oddMajor,sine_odd,cos_step_pi,mul_one,cos_pi]
  field_simp
  ring

end SmallCaps
