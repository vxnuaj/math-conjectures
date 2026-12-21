import EvenKhintchine.FiveLayers
import EvenKhintchine.PathResult

noncomputable section
namespace EK.Five
open Real Finset Cube Lattice
variable {w : Vec} {p u : ℝ}

def point : Vec := fun i => if i = 0 then 1 else 0

theorem point_frame : Frame point := by constructor <;> rw [sum5] <;> norm_num [point,Fin.ext_iff]

theorem point_formula (p u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    16*moment (row u point) p = |5-u|^p +
      (4*(3-u)^p+(3+u)^p)+(6*(1-u)^p+4*(1+u)^p) := by
  rw [row_formula point_frame,sum5,sum_edges (fun x => |1-u+2*u*x|^p)]
  norm_num [point,Fin.ext_iff]
  rw [show 3-u+2*u=3+u by ring,show 1-u+2*u=1+u by ring,
    abs_of_nonneg (by linarith [hu.1] : 0 ≤ 3+u),abs_of_nonneg (by linarith [hu.2] : 0 ≤ 3-u),
    abs_of_nonneg (by linarith [hu.1] : 0 ≤ 1+u),abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1-u)]
  ring

theorem row_bound (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 2 < p) (hv : p < 3) :
    16*moment (row u w) p + (p-2)*u^3*loss w/10 ≤ 16*moment (row u point) p := by
  rcases hu.1.eq_or_lt with rfl|h0
  · rw [show row 0 w=row 0 point by funext i;simp [row]];simp
  have h1 := layer_estimate h.sum h.sq h.vertex_abs
    (show 0 ≤ 3-u by linarith [hu.2]) (by positivity : 0 < 2*u) hp hv
  have h2 := layer_estimate h.edge_sum h.edge_two h.edge_abs
    (show 0 ≤ 1-u by linarith [hu.2]) (by positivity : 0 < 2*u) hp hv
  have h3 := cubic_at_least (show 0 ≤ 1-u by linarith [hu.2]) (by positivity : 0 < 2*u)
    (by linarith) hp hv
  have h4 : (p-2)*u^3 ≤ cubic p (1-u) (2*u) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 3*(1-u+2*u))
    have h5 := mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ (p-2)*u^3)
    linarith only [h3,h5,show 0 ≤ (p-2)*u^3 by positivity]
  rw [show 3-u+2*u=3+u by ring] at h1
  rw [show 1-u+2*u=1+u by ring] at h2
  rw [row_formula h,point_formula _ _ hu]
  push_cast at h1 h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h4 h.loss_nn]

def scale (u : ℝ) := √(4+(1-u)^2)
def vec (u : ℝ) (w : Vec) : Vec := fun i => row u w i/scale u

theorem scale_pos (u : ℝ) : 0 < scale u := by unfold scale;positivity

theorem point_vec (u : ℝ) : vec u point = oneSmall 4 (1-u) := by
  funext i
  cases i using Fin.cases <;> simp [vec,row,scale,point,oneSmall]

theorem row_eq (p u : ℝ) (w : Vec) : moment (row u w) p = (scale u)^p * moment (vec u w) p := by
  change _ = _ * avg (fun s => |value (vec u w) s|^p)
  rw [← avg_mul]
  apply avg_congr
  intro s
  have hs := scale_pos u
  have hh : value (vec u w) s = value (row u w) s/scale u := by
    simp only [vec,value,div_mul_eq_mul_div,sum_div]
  rw [hh,abs_div,abs_of_pos hs,div_rpow (abs_nonneg _) hs.le,mul_div_cancel₀ _ (by positivity)]

theorem vec_comparison (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 2 < p) (hv : p < 3) :
    moment (vec u w) p + (p-2)*(u^3*loss w/4000) ≤ moment (oneSmall 4 (1-u)) p := by
  have hh := row_bound h hu hp hv
  rw [row_eq,row_eq,point_vec] at hh
  have hs := scale_pos u
  have h1 : scale u ^ p ≤ 25 := by
    have h2 : 1 ≤ scale u := by unfold scale;rw [one_le_sqrt];nlinarith [sq_nonneg (1-u)]
    refine le_trans (rpow_le_rpow_of_exponent_le h2 (by linarith : p ≤ 4)) ?_
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,rpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,
      scale,sq_sqrt (by positivity)]
    have h3 : 4+(1-u)^2 ≤ 5 := by nlinarith [hu.1,hu.2]
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*(scale u)^p)
  have h0 := sub_pos.mpr hp
  have h2 := hu.1
  have h3 := h.loss_nn
  linarith only [hh,mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (p-2)*u^3*loss w)]

end EK.Five
