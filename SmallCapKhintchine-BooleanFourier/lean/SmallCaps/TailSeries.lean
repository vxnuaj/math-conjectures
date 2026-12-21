import SmallCaps.TailDenom

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! Uniform error for the regular part of the geometric multiplier. -/

def bernPoly (w : ℂ) := 1+w/2+w^2/12
def truncExp (w : ℂ) := 1-w+w^2/2-w^3/6+w^4/24

theorem truncExp_bound {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp (-w)-truncExp w‖ ≤ ‖w‖^5 := by
  have he := Complex.exp_bound (show ‖-w‖ ≤ 1 by rwa [norm_neg]) (n := 5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have heq : truncExp w = ∑ m ∈ range 5, (-w)^m / ↑m.factorial := by
    norm_num [Finset.sum_range_succ,Nat.factorial,truncExp]
    ring
  rw [heq]
  norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith only [he,show 0 ≤ ‖w‖^5 by positivity]

theorem bernPoly_bound {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖bernPoly w‖ ≤ 2 := by
  unfold bernPoly
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (le_refl _)).trans
  norm_num [norm_div,norm_pow]
  nlinarith only [hw,norm_nonneg w]

theorem bernPoly_error {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w-bernPoly w*(1-Complex.exp (-w))‖ ≤ 3*‖w‖^5 := by
  have he : w-bernPoly w*(1-Complex.exp (-w)) =
      bernPoly w * (Complex.exp (-w)-truncExp w) + w^5 * (1/144+w/288) := by
    unfold bernPoly truncExp
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_pow]
  have hb : ‖(1:ℂ)/144+w/288‖ ≤ 1 := by
    apply (norm_add_le _ _).trans
    norm_num [norm_div]
    linarith only [hw]
  exact (add_le_add (mul_le_mul (bernPoly_bound hw) (truncExp_bound hw)
    (norm_nonneg _) (by norm_num)) (mul_le_of_le_one_right (by positivity) hb)).trans_eq (by ring)

theorem ray_top (hα : 0 < α) (u : ℝ) : ‖ray α (2*u)‖ ≤ α + 2*|u| := by
  unfold ray
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hα,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem ray_sep (hα : 0 < α) (hα' : α ≤ 1) (hu : |u| ≤ π - 1/100) :
    ‖ray α (2*u)‖ ≤ 1602 * ‖sep α u‖ := (ray_top hα _).trans (sep_ray hα hα' hu)

theorem inv_bernPoly (hα : 0 < α) (hα' : α ≤ 1/10) (hu : |u| ≤ 1/100) :
    ‖(sep α u)⁻¹ - bernPoly (ray α (2*u))/ray α (2*u)‖ ≤ 4806 * ‖ray α (2*u)‖^3 := by
  let w := ray α (2*u)
  have hw : ‖w‖ ≤ 1 := (ray_top hα u).trans (by linarith only [hα',hu])
  have hb := bernPoly_error hw
  have hd := ray_sep hα (by linarith only [hα']) (show |u| ≤ π-1/100 by linarith only [hu,pi_gt_three])
  change ‖w‖ ≤ _ at hd
  have hne : w ≠ 0 := ray_ne hα _
  have heq : (sep α u)⁻¹-bernPoly w/w = (w-bernPoly w*sep α u)/(sep α u*w) := by
    have hs := sep_ne hα u
    field_simp
  rw [heq,norm_div,norm_mul,div_le_iff₀ (mul_pos (norm_pos_iff.mpr (sep_ne hα u))
    (norm_pos_iff.mpr hne)),sep_exp]
  apply hb.trans
  rw [← sep_exp]
  change 3*‖w‖^5 ≤ 4806 * ‖w‖^3 * (‖sep α u‖ * ‖w‖)
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ ‖w‖^4 by positivity)]

end SmallCaps.GV

