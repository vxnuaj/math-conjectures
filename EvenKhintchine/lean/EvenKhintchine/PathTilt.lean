import EvenKhintchine.PathDerivative

noncomputable section
namespace EK.Lattice
open Real Set
variable {m z t q x y : ℝ}

def tilt (z t : ℝ) := t^2*(1-t)^2 + z*t^2*(3-2*t)
def tilting (m q z t : ℝ) := (m+t^2)^(r q + 1)*(1-2*t+3*z)
def adjust (m q z t : ℝ) := (2*q/(10000*m^2*(q+2)))*tilting m q z t

theorem tilt_deriv (z t : ℝ) :
    HasDerivAt (tilt z) (2*t*(1-t)*(1-2*t+3*z)) t := by
  have h := hasDerivAt_id' t
  convert! (((h.pow 2).mul ((h.const_sub 1).pow 2)).add
    (((h.pow 2).const_mul z).mul ((h.const_mul 2).const_sub 3))) using 1
  simp only [Pi.pow_apply];ring

theorem denom_upper (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hu : q < 1) :
    (m+t^2)^(r q) ≤ 3*m*m^(q/2) := by
  have h1 : m+t^2 ≤ 3/2*m := by nlinarith [ht.1,ht.2]
  have h2 := rpow_le_rpow (by positivity) h1 (show 0 ≤ r q by unfold r;positivity)
  have h3 := rpow_le_rpow_of_exponent_le (show 1 ≤ (3:ℝ)/2 by norm_num)
    (show r q ≤ 2 by unfold r;linarith)
  rw [rpow_two] at h3
  apply h2.trans
  rw [mul_rpow (by norm_num) (by linarith)]
  apply (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ m^(r q))).trans
  rw [show r q=q/2+1 by unfold r;ring,rpow_add_one (by linarith : m≠0)]
  linarith only [show 0 ≤ m*m^(q/2) by positivity]

theorem tilting_deriv (hm : 2 ≤ m) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : -(1/4) ≤ z) (hq : 0 < q) (hu : q < 1) :
    ∃ d : ℝ, HasDerivAt (tilting m q z) d t ∧ -24*m^2*m^(q/2) ≤ d := by
  let a := (r q+1)*2*t*(1-2*t+3*z)-2*(m+t^2)
  have h0 : 0 < m+t^2 := by positivity
  have h := hasDerivAt_id' t
  refine ⟨a*(m+t^2)^(r q),?_,?_⟩
  · convert! ((((h.pow 2).const_add m).rpow_const (p:=r q+1) (.inl h0.ne')).mul
      (((h.const_mul 2).const_sub 1).add_const (3*z))) using 1
    norm_num
    rw [rpow_add_one h0.ne']
    unfold a;ring
  · have h1 : 0 ≤ (r q+1)*2*t := by have := ht.1;unfold r;positivity
    have h2 : (r q+1)*2*t ≤ 5 := by unfold r;nlinarith [ht.1,ht.2]
    have h3 : -(2:ℝ) ≤ 1-2*t+3*z := by linarith [ht.2]
    have h4 : -8*m ≤ a := by
      unfold a;nlinarith [mul_le_mul_of_nonneg_left h3 h1,ht.1,ht.2]
    exact (show -24*m^2*m^(q/2) = -8*m*(3*m*m^(q/2)) by ring).trans_le
      ((mul_le_mul_of_nonpos_left (denom_upper hm ht hq hu) (by linarith)).trans
        (mul_le_mul_of_nonneg_right h4 (by positivity)))

theorem adjust_slope (hm : 2 ≤ m) (hz : -(1/4) ≤ z) (hq : 0 < q) (hu : q < 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo x 1) :
    adjust m q z x - q*m^(q/2)/64*(y-x) < adjust m q z y := by
  have hd (t : ℝ) (ht : t ∈ Icc x y) :=
    tilting_deriv hm (show t ∈ Icc (0:ℝ) 1 from ⟨hx.1.le.trans ht.1,ht.2.trans hy.2.le⟩) hz hq hu
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (tilting m q z) hy.1
    (fun t ht => (hd t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd',hh⟩ := hd t (Ioo_subset_Icc_self ht)
  rw [hd'.deriv] at he
  rw [he,le_div_iff₀ (sub_pos.mpr hy.1)] at hh
  have h0 : 0 < 2*q/(10000*m^2*(q+2)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hh h0.le
  have h2 : 2*q/(10000*m^2*(q+2))*(24*m^2*m^(q/2)) < q*m^(q/2)/64 := by
    field_simp
    linarith
  unfold adjust
  linarith only [h1,mul_lt_mul_of_pos_right h2 (sub_pos.mpr hy.1)]

end EK.Lattice
