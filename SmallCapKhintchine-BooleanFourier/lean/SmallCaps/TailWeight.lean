import SmallCaps.TailJump
import SmallCaps.TailSeries

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def pole (t v : ℝ) : ℂ := (t:ℂ)/ray t v
def adj (t h : ℝ) := t*h + (t*h)^2/3

theorem ray_cube (hα : 0 < α) (hα' : α ≤ 1/10) (hu : 0 ≤ u) (hu' : u ≤ 1/100) :
    ‖ray α (2*u)‖^3 ≤ α^3 + 6*u := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (ray_top hα u) 3
  rw [abs_of_nonneg hu] at he
  have ha : α+2*u ≤ 1 := by linarith only [hα',hu']
  have hb : (α+2*u)^2 ≤ 1 := by nlinarith only [ha,hα,hu]
  linarith only [he,mul_le_mul_of_nonneg_right hb hu,show 0 ≤ α*u^2 by positivity,
    show 0 ≤ u^3 by positivity]

theorem weight_split (ht : 0 < t) (hh : 0 < h) (v : ℝ) :
    let w := ray (2*t*h) (2*(h*v))
    bandWeight t h v - (pole t v + ↑(adj t h)) =
      ↑(2*t*h : ℝ) * ((sep (2*t*h) (h*v))⁻¹-bernPoly w/w) +
      ↑(t*h/π : ℝ)*I*jump (2*t*h) (h*v) + ↑(t*h^2*v/3 : ℝ)*I := by
  dsimp only
  have hr : ray (2*t*h) (2*(h*v)) = ↑(2*h : ℝ) * ray t v := by
    unfold ray
    push_cast
    ring
  rw [bandWeight,mult_mid,hr,pole,adj,bernPoly]
  have hne := ray_ne ht v
  have hs := sep_ne (by positivity : 0 < 2*t*h) (h*v)
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp
  unfold ray
  ring

theorem weight_error1 (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    ‖bandWeight t h v - (pole t v + ↑(adj t h))‖ ≤
      80000*(t^4*h^4 + t*h^2*v) := by
  have ht := H.tpos
  have hh := H.pos
  have hu' : |h*v| ≤ 1/100 := by rwa [abs_of_nonneg (by positivity : 0 ≤ h*v)]
  have hα : 0 < 2*t*h := by positivity
  have hα' : 2*t*h ≤ 1/10 := by linarith only [H.th]
  have he := (inv_bernPoly hα hα' hu').trans
    (mul_le_mul_of_nonneg_left (ray_cube hα hα' (by positivity) hu) (by norm_num))
  have hj := jump_bound hα (by linarith only [hα']) (hu'.trans (by linarith only [pi_gt_three]))
  rw [abs_of_nonneg (by positivity : 0 ≤ h*v)] at hj
  rw [weight_split ht hh]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hα,abs_of_pos (by positivity : 0 < t*h/π),
    abs_of_nonneg (by positivity : 0 ≤ t*h^2*v/3)]
  have hg := mul_le_mul (div_le_self (by positivity : 0 ≤ t*h) (by linarith only [pi_gt_three] : 1 ≤ π))
    hj (norm_nonneg _) (by positivity)
  linarith only [hg,mul_le_mul_of_nonneg_left he hα.le,show 0 ≤ t^4*h^4 by positivity,
    show 0 ≤ t*h^2*v by positivity]

theorem weight_error (H : Band a t h) (hv : 0 ≤ v) (hu : h*v ≤ 1/100) :
    ‖bandWeight t h v - (pole t v + ↑(adj t h))‖ ≤
      deficit a t/t^3 * (2000000000*(1+v)) := by
  have ht := H.tpos
  have hm : t^4*h^4 ≤ 1300*(t*h^2) := by
    linarith only [mul_le_mul_of_nonneg_right H.size (sq_nonneg h),
      mul_le_mul_of_nonneg_right H.bound (sq_nonneg h),
      mul_le_mul_of_nonneg_right H.large (sq_nonneg h),sq_nonneg h]
  have he : t*h^2 ≤ 13*(deficit a t/t^3) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [H.size]
  have hd := H.dpos
  linarith only [weight_error1 H hv hu,hm,he,mul_le_mul_of_nonneg_right he hv,
    show 0 ≤ deficit a t/t^3 by positivity, show 0 ≤ deficit a t/t^3*v by positivity]

theorem pole_norm (ht : 0 < t) (v : ℝ) : ‖pole t v‖ ≤ 1 := by
  rw [pole,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    div_le_iff₀ (norm_pos_iff.mpr (ray_ne ht v)),one_mul]
  exact ray_norm_ge _ _

theorem pole_re (t v : ℝ) : (pole t v).re = ‖weight t v‖ := by
  rw [pole,Complex.div_re,ray_re,ray_im,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.sq_norm,ray_norm,weight_norm]
  ring

theorem pole_im (t v : ℝ) : (pole t v).im = -(t*v/(t^2+v^2)) := by
  rw [pole,Complex.div_im,ray_re,ray_im,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.sq_norm,ray_norm]
  ring

theorem adj_pos (H : Band a t h) : 0 < adj t h := by
  have ht := H.tpos
  have hh := H.pos
  unfold adj
  positivity

theorem adj_le (H : Band a t h) : adj t h ≤ 80/t := by
  have ht := H.tpos
  have hh := H.pos
  have hy : t^2*h ≤ 40 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    linarith only [H.size,H.bound]
  have hb : adj t h ≤ 2*t*h := by
    unfold adj
    linarith only [mul_le_mul_of_nonneg_left H.th (mul_pos ht hh).le,mul_pos ht hh]
  apply hb.trans
  rw [le_div_iff₀ ht]
  linarith only [hy]

theorem pole_adj (H : Band a t h) (v : ℝ) : ‖pole t v + ↑(adj t h)‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (adj_pos H)]
  linarith only [pole_norm H.tpos v,adj_le H,
    show 80/t ≤ 1 from (div_le_iff₀ H.tpos).mpr (by linarith only [H.large])]

end SmallCaps.GV

