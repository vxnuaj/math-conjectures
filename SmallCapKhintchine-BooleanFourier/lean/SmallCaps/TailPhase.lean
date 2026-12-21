import SmallCaps.TailSpacing

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def scatter (a : Vec n) (v : ℝ) := ∑ i, sin (a i*v)^2

def surplus (t v x : ℝ) := π^2 - (v^2 + 4/15*(t*π)^2)*truncSq t x

theorem surplus_eq (t v x : ℝ) :
    surplus t v x * (1 + 4/15*(t*x)^2) = π^2-(x*v)^2 := by
  unfold surplus truncSq
  field_simp
  ring

theorem sine_near (hx : |x| ≤ π/2) : x^2 ≤ 4*sin x^2 := by
  have h := mul_le_sin (abs_nonneg x) hx
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
  have hs : sin |x| ≤ |sin x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_abs_self _
    rw [abs_of_nonpos hx,sin_neg]; exact neg_le_abs _
  have h' : |x| ≤ 2*|sin x| := by
    linarith only [h,mul_le_mul_of_nonneg_left hs pi_pos.le,
      mul_le_mul_of_nonneg_right pi_lt_four.le (abs_nonneg (sin x))]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h' 2,sq_abs x,sq_abs (sin x)]

theorem sine_far (hx : π/2 ≤ |x|) : π^2 - x^2 ≤ π^2 * |sin x| := by
  rcases le_total π |x| with h|h
  · exact le_trans (sub_nonpos.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ pi_pos.le h 2)) (by positivity)
  have hp := mul_le_sin (sub_nonneg.mpr h) (by linarith only [hx] : π - |x| ≤ π/2)
  have hs : sin |x| ≤ |sin x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_abs_self _
    rw [abs_of_nonpos hx,sin_neg]; exact neg_le_abs _
  rw [sin_pi_sub,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hp
  linarith only [mul_le_mul_of_nonneg_left hp pi_pos.le, sq_nonneg (π - |x|),sq_abs x,
    mul_le_mul_of_nonneg_left hs (sq_nonneg π)]

theorem surplus_point (t x : ℝ) (hv : 0 < v) :
    x^2 * surplus t v x ≤
      π^2 * (4/v^2 * sin (x*v)^2 + x^2 * |sin (x*v)|) := by
  rcases le_total |x*v| (π/2) with hy|hy
  · have hi : x^2 ≤ 4/v^2*sin (x*v)^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [sine_near hy]
    have hu : surplus t v x ≤ π^2 :=
      sub_le_self _ (by unfold truncSq; positivity)
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg x)).trans
    rw [mul_comm (x^2)]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg π)
  have hu : surplus t v x ≤ π^2 * |sin (x*v)| := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + 4/15*(t*x)^2)
    rw [surplus_eq]
    exact (sine_far hy).trans (le_mul_of_one_le_right (by positivity) (by nlinarith))
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg x)).trans
  rw [mul_add, mul_left_comm]
  exact le_add_of_nonneg_left (by positivity)

theorem scatter_nn (a : Vec n) (v : ℝ) : 0 ≤ scatter a v := by unfold scatter; positivity

theorem scatter_sum (H : Band a t h) (hv : 0 < v) :
    surplus t v h ≤ π^2 * (4/v^2 * scatter a v + 35*h*√(scatter a v)) := by
  have hh := H.pos
  have hp : 0 ≤ ∑ i, a i^2*|sin (a i*v)| := by positivity
  have hc : ∑ i, a i^2*|sin (a i*v)| ≤ 35*h*√(scatter a v) := by
    apply (sq_le_sq₀ hp (by positivity)).mp
    have hi := sum_mul_sq_le_sq_mul_sq univ (fun i => a i^2) (fun i => |sin (a i*v)|)
    simp only [sq_abs,← pow_mul,show (2:ℕ)*2=4 by rfl] at hi
    rw [mul_pow,sq_sqrt (scatter_nn a v)]
    apply hi.trans
    apply mul_le_mul_of_nonneg_right _ (scatter_nn a v)
    change fourth a ≤ _
    linarith only [H.qle,sq_nonneg h]
  have hs := sum_le_sum (s := univ) (fun i _ => surplus_point t (a i) hv)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← scatter] at hs
  apply le_trans _ (hs.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hc) (sq_nonneg π)))
  unfold surplus
  simp_rw [mul_sub,mul_left_comm (a _ ^ 2) (v^2 + 4/15*(t*π)^2)]
  rw [sum_sub_distrib,← sum_mul,← normSq,H.unit,one_mul,← mul_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left H.avg (by positivity)) _


theorem scatter_peak (H : Band a t h) (hv : 1/100 ≤ h*v) (hu : h*v ≤ π) :
    π/h-v ≤ 400000*√(scatter a v) := by
  have hh := H.pos
  have hv' : 0 < v := pos_of_mul_pos_right (by linarith only [hv] : 0 < h*v) hh.le
  have hs := scatter_nn a v
  let d := h*√(scatter a v)
  have hd : 0 ≤ d := by unfold d; positivity
  rw [sub_le_iff_le_add,div_le_iff₀ hh]
  suffices hf : π - h*v ≤ 400000*d by unfold d at hf; linarith only [hf]
  rcases le_total 1 d with hi|hi
  · linarith only [hi,hv,pi_lt_four]
  have hl : 4/v^2 ≤ 40000*h^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hv 2]
  have he : 4/v^2 * scatter a v + 35*h*√(scatter a v) ≤ 40035*d := by
    have he' : h^2 * scatter a v ≤ d := by
      have hh' : d^2 ≤ d := by nlinarith only [hi,hd]
      rwa [show d^2=h^2*scatter a v by unfold d; rw [mul_pow,sq_sqrt hs]] at hh'
    unfold d at *
    linarith only [he',mul_le_mul_of_nonneg_right hl hs]
  have hp : 1 + 4/15*(t*h)^2 ≤ 2 := by
    have hb := pow_le_pow_left₀ (mul_pos H.tpos hh).le H.th 2
    linarith only [hb]
  have hf := mul_le_mul ((scatter_sum H hv').trans (mul_le_mul_of_nonneg_left he (sq_nonneg π)))
    hp (by positivity) (by positivity)
  rw [surplus_eq] at hf
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [hf,mul_nonneg (mul_pos hh hv').le (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right pi_lt_four.le (show 0 ≤ π*d by positivity),
    show 0 ≤ π*d by positivity]

end SmallCaps.GV

