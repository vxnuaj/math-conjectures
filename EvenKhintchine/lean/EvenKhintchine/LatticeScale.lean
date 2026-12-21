import EvenKhintchine.LatticePower

noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {m q u v t z : ℝ}

def r (q : ℝ) := 1+q/2
def factor (q : ℝ) := r q*(1+q)
def loss (m t q : ℝ) := (1-(1-t/(m+1))^(q/2))/q
def time (m t : ℝ) := -log (1-t/(m+1))/2
def Z (m q : ℝ) := m * loss m 1 q / factor q
def rate (m q : ℝ) := ∫ t in (0:ℝ)..1, loss m t q

theorem factor_pos (hq : 0 < q) : 0 < factor q := by unfold factor r;positivity

theorem base_pos (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1-t/(m+1) := by
  rw [sub_pos,div_lt_iff₀ (by linarith : 0<m+1)]
  linarith [ht.2]

theorem time_bound (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ time m t ∧ time m t ≤ t/(2*m) := by
  have h := base_pos hm ht
  have ht0 := ht.1
  have h1 := log_nonpos h.le (show 1-t/(m+1) ≤ 1 by
    linarith [show 0 ≤ t/(m+1) by positivity])
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at h2
  have h3 : (1-t/(m+1))⁻¹ ≤ 1+t/m := by
    rw [inv_le_iff_one_le_mul₀ h]
    field_simp
    nlinarith [ht.2]
  unfold time
  constructor
  · linarith
  · rw [show t/(2*m)=t/m/2 by field_simp]
    linarith

theorem loss_eq (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) (q : ℝ) :
    loss m t q = (1-exp (-(time m t)*q))/q := by
  rw [loss,rpow_def_of_pos (base_pos hm ht),time];ring_nf

theorem loss_bounds (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q ≤ 1) :
    t/(2*(m+1)) ≤ loss m t q ∧ loss m t q ≤ t/(2*m) := by
  constructor
  · have hh := (Strip.frac_sandwich (half_pos hq) (by linarith) (base_pos hm ht).le).2
    rw [loss,le_div_iff₀ hq,show t/(2*(m+1))=t/(m+1)/2 by field_simp]
    linarith only [hh]
  · rw [loss_eq hm ht]
    apply le_trans _ (time_bound hm ht).2
    rw [div_le_iff₀ hq]
    linarith [add_one_le_exp (-time m t*q)]

theorem exponential_tangent (hz : 0 ≤ z) :
    1-z^2/2 ≤ (1+z)*exp (-z) ∧ (1+z)*exp (-z) ≤ 1 := by
  constructor
  · let f := fun x => (1+x)*exp (-x)+x^2/2
    have hd (x : ℝ) : HasDerivAt f (x*(1-exp (-x))) x := by
      have h := hasDerivAt_id' x
      convert! ((h.const_add 1).mul h.neg.exp).add ((h.pow 2).div_const 2) using 1
      norm_num;ring
    have ht : MonotoneOn f (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      intro x hx
      have h : 0 ≤ x := interior_subset hx
      rw [(hd x).deriv]
      exact mul_nonneg h (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
    have hh := ht self_mem_Ici hz hz
    simp [f] at hh;linarith
  · rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),add_comm]
    exact add_one_le_exp _

theorem loss_diff (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) (hu : 0 < u) (huv : u < v) :
    -(v-u)/(8*m^2) ≤ loss m t v-loss m t u ∧ loss m t v ≤ loss m t u := by
  let b := time m t
  let d := fun q : ℝ => ((1+b*q)*exp (-(b*q))-1)/q^2
  have h0 : 0 ≤ b := (time_bound hm ht).1
  have h1 : b ≤ 1/(2*m) :=
    (time_bound hm ht).2.trans (div_le_div_of_nonneg_right ht.2 (by positivity))
  have hd (q : ℝ) (hq : 0 < q) : HasDerivAt (loss m t) (d q) q := by
    rw [show loss m t = _ from funext (loss_eq hm ht)]
    have h := hasDerivAt_id' q
    convert! ((((h.const_mul (-b)).exp).const_sub 1).div h hq.ne') using 1
    unfold d;rw [neg_mul];ring_nf
  obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope _ d huv
    (fun x hx => (hd x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hu.trans hx.1))
  have hq0 := hu.trans hq.1
  have hx := exponential_tangent (mul_nonneg h0 hq0.le)
  have h2 : -(b^2/2) ≤ d q := by
    unfold d;rw [le_div_iff₀ (by positivity : 0 < q^2)]
    linarith only [hx.1]
  have h3 : d q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sq_nonneg _)
  have h4 : b^2/2 ≤ 1/(8*m^2) := by
    refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by norm_num)) ?_
    field_simp
    norm_num
  rw [he,le_div_iff₀ (sub_pos.mpr huv)] at h2
  rw [he,div_le_iff₀ (sub_pos.mpr huv)] at h3
  constructor
  · rw [show -(v-u)/(8*m^2) = -(1/(8*m^2))*(v-u) by ring]
    linarith only [h2,mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr huv.le)]
  · linarith only [h3]

end EK.Lattice
