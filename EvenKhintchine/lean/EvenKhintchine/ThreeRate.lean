import EvenKhintchine.ThreeLow
import EvenKhintchine.LayerDistance
import EvenKhintchine.FiveEnd

noncomputable section
namespace EK.Three
open Real Finset Cube Transition Layer
variable {w : Vec} {p u : ℝ}

theorem layer_formula (v : Vec) (p : ℝ) :
    4*moment v p = |∑ i,v i|^p + (∑ i,|(∑ j,v j)-2*v i|^p) := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change 4 * avg (fun s => |value v s|^p) = _
  rw [avg_step,avg_step,avg_step]
  simp only [value_cons,sign,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg]
  norm_num [avg,value,drop,Fin.reduceFinMk,Fin.isValue]
  simp only [abs_power_sq]
  ring_nf

theorem row_formula (h : Frame w) (p u : ℝ) :
    4*moment (row u w) p = |3-u|^p + ∑ i, |1-u+2*u*w i|^p := by
  have ht : ∑ i,row u w i=3-u := by rw [h.row_sum];norm_num
  have hi (i) : 3-u-2*row u w i=1-u+2*u*w i := by unfold row;ring
  rw [layer_formula,ht]
  simp only [hi]

theorem row_bound (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 2 < p) (hv : p < 3) :
    4*moment (row u w) p + (p-2)*u^3*Layer.loss w/2 ≤ 4*moment (row u (point 2)) p := by
  rcases hu.1.eq_or_lt with rfl|h0
  · rw [show row 0 w=row 0 (point 2) by funext i;simp [row]];simp
  have h1 := Five.layer_estimate h.sum h.sq (h.vertex_abs (by decide))
    (show 0 ≤ 1-u by linarith [hu.2]) (by positivity : 0 < 2*u) hp hv
  have h2 := Five.cubic_at_least (show 0 ≤ 1-u by linarith [hu.2]) (by positivity : 0 < 2*u)
    (by linarith) hp hv
  have h3 : (p-2)*u^3 ≤ Five.cubic p (1-u) (2*u) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 3*(1-u+2*u))
    have h4 := mul_le_mul_of_nonneg_right hu.2 (by positivity : 0 ≤ (p-2)*u^3)
    linarith only [h2,h4,show 0 ≤ (p-2)*u^3 by positivity]
  rw [row_formula h,row_formula (point_frame 2),Fin.sum_univ_three (fun i =>
    |1-u+2*u*point 2 i|^p)]
  norm_num [point,Fin.ext_iff]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-u+2*u),
    abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1-u)]
  push_cast at h1
  linarith only [h1,mul_le_mul_of_nonneg_right h3 h.loss_nn]

theorem compare (hp : 2 < p) (hv : p < 3) : comparison 2 p := by
  intro w h u hu
  have hh := row_bound h hu hp hv
  rw [row_eq (by decide),row_eq (by decide),point_vec] at hh
  have hs := scale_pos (by decide : 0 < 2) u
  have h1 : scale 2 u ^ p ≤ 9 := by
    have h2 : 1 ≤ scale 2 u := by unfold scale;rw [one_le_sqrt];push_cast;nlinarith [sq_nonneg (1-u)]
    refine le_trans (rpow_le_rpow_of_exponent_le h2 (by linarith : p ≤ 4)) ?_
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,rpow_natCast,show (4:ℕ)=2*2 by decide,pow_mul,scale_sq]
    push_cast
    have h3 : 2+(1-u)^2 ≤ 3 := by nlinarith [hu.1,hu.2]
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(scale 2 u)^p)
  have h0 := sub_pos.mpr hp
  have h2 := hu.1
  have h3 := h.loss_nn
  have hn : 0 ≤ (p-2)*u^3*Layer.loss w := by positivity
  push_cast
  linarith only [hh,hn,mul_le_mul_of_nonneg_right h1 hn]

theorem split (hp : 2 < p) (hu : p < 3) : SplitGap 2 (1/3600000) p := by
  intro a ha
  rcases le_total (∑ i,|a i|) (√2) with hl|hl
  · apply le_max_of_le_right
    linarith only [low ha hl hp (by linarith),mul_nonneg (sub_nonneg.mpr hp.le) (padCost_nn a)]
  exact high (by decide) (by decide) hp hu (compare hp hu) ha (by exact_mod_cast hl)

theorem log_rate (a : Vec) (ha : ∑ i,a i^2=1) :
    entropy a + 1/3600000*padCost a ≤ entropy (flat 2) := by
  have h1 := Lattice.branch_log (by decide : 0<2) ha (1/3600000*padCost a)
    (1/3600000*Transition.cost a (flat 3))
    (fun p hp hu => by rw [max_comm];exact split hp hu a ha)
  have h2 := Lattice.entropy_separation (by decide : 2 ≤ 2) (by decide)
  have h3 := Lattice.off_first (by decide : Even 2)
  have h4 := Lattice.off_lower (by decide : Even 2) (by decide) zero_lt_one le_rfl
  simp only [rpow_one,h3] at h4
  have h5 := one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 1/2)
  have h6 : padCost a ≤ 2*Transition.cost a (flat 3)+8/9 := by
    have hh := (cost_compare (by decide : 0 < 2) a).2
    push_cast at hh;linarith only [hh]
  have h7 : Transition.cost a (flat 3) ≤ 20 := by
    let b (i) := |a i|
    have hb : ∑ i,b i^2=1 := by simpa [b] using ha
    have hc := Five.cost_le (by decide) hb (flat_unit (by decide)) (fun i => abs_nonneg _)
      (fun i => by unfold flat;positivity)
    have ht : ∑ i,(b i-flat 3 i)^2 ≤ 4 := by
      have hh := sum_le_sum (s:=univ) fun i _ =>
        show (b i-flat 3 i)^2 ≤ 2*b i^2+2*flat 3 i^2 by linarith only [sq_nonneg (b i+flat 3 i)]
      rw [sum_add_distrib,← mul_sum,← mul_sum,hb,flat_unit (by decide)] at hh
      linarith only [hh]
    rw [show Transition.cost a (flat 3) = Transition.cost b (flat 3) by simp [b,Transition.cost]]
    linarith only [hc,ht]
  push_cast at h2 h4
  apply le_sub_iff_add_le.mp
  exact h1.trans (max_le le_rfl (by linarith only [h2,h4,h5,h6,h7]))

end EK.Three

namespace EK.Hilbert
open Transition
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ}

theorem three_rate {v : Fin 3 → H} (hp : 2 < p) (hu : p < 3) (hv : unit v) :
    momentH v p ≤ max (moment (flat 3) p - (p-2)*(reduced (1/3600000) * fullPenalty v))
      (moment (flat 2) p - (p-2)*(reduced (1/3600000) * padPenalty v)) :=
  split_lift (by decide) hp (by linarith) (by norm_num) (Three.split hp hu) hv

theorem three_log_rate {v : Fin 3 → H} (hv : unit v) :
    entropyH v + reduced (1/3600000)*padPenalty v ≤ entropy (flat 2) :=
  pad_log_lift (by decide) (by norm_num) Three.log_rate hv

theorem five_rate {v : Fin 5 → H} (hp : 2 < p) (hu : p < 3) (hv : unit v) :
    momentH v p ≤ max (moment (flat 5) p - (p-2)*(reduced ((p-2)/64000000) * fullPenalty v))
      (moment (flat 4) p - (p-2)*(reduced ((p-2)/64000000) * padPenalty v)) :=
  split_lift (by decide) hp (by linarith) (by linarith) (Five.split hp hu) hv

end EK.Hilbert
