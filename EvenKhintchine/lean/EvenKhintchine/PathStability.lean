import EvenKhintchine.PathTilt

noncomputable section
namespace EK.Lattice
open Real Set
variable {m : ℕ} {q p z t : ℝ}

def corrected (m : ℕ) (q z t : ℝ) :=
  path m (q+2) t + q/(10000*(m:ℝ)^2)*tilt z t

def numerator (m : ℕ) (q z t : ℝ) := H m q t/(1-t)+adjust m q z t

theorem corrected_deriv (he : Even m) (hm : 2 ≤ m) (hq : 0 < q)
    (ht : t ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt (corrected m q z) (c*numerator m q z t) t := by
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  have h2 : 0 < ((m:ℝ)+t^2)^(r q+1) := by positivity
  refine ⟨(q+2)*t*(1-t)/((m:ℝ)+t^2)^(r q+1),by positivity,?_⟩
  convert! (path_deriv he ht q).add ((tilt_deriv z t).const_mul (q/(10000*(m:ℝ)^2))) using 1
  unfold numerator adjust tilting
  field_simp

theorem corrected_bound (he : Even m) (hm : 2 ≤ m) (hq : 0 < q) (hu : q < 1)
    (hz : -(1/4) ≤ z) (ht : t ∈ Icc (0:ℝ) 1) :
    corrected m q z t ≤ max (corrected m q z 0) (corrected m q z 1) := by
  have hc : Continuous (corrected m q z) := by
    unfold corrected tilt
    exact (path_cont (by omega) (by positivity)).add (by fun_prop)
  have hd (x) (hx : x ∈ Ioo (0:ℝ) 1) := corrected_deriv he hm hq hx z
  by_contra! h
  rw [max_lt_iff] at h
  have h0 := ht.1.lt_of_ne (by rintro rfl;exact lt_irrefl _ h.1)
  have h1 := ht.2.lt_of_ne (by rintro rfl;exact lt_irrefl _ h.2)
  obtain ⟨x,hx,ex⟩ := exists_deriv_eq_slope _ h0 hc.continuousOn (fun s hs =>
    (hd s ⟨hs.1,hs.2.trans h1⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨y,hy,ey⟩ := exists_deriv_eq_slope _ h1 hc.continuousOn (fun s hs =>
    (hd s ⟨h0.trans hs.1,hs.2⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans h1⟩
  have hy' : y ∈ Ioo x 1 := ⟨hx.2.trans hy.1,hy.2⟩
  obtain ⟨c,hc,dc⟩ := hd x hx'
  obtain ⟨d,hd,dd⟩ := hd y ⟨h0.trans hy.1,hy.2⟩
  rw [dc.deriv] at ex
  rw [dd.deriv] at ey
  have h2 := pos_of_mul_pos_right
    (ex.symm ▸ div_pos (sub_pos.mpr h.1) (sub_pos.mpr h0) :
      0 < c * numerator m q z x) hc.le
  have h3 : numerator m q z x < numerator m q z y := by
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    unfold numerator
    linarith only [H_slope he hm hq hu hx' hy',adjust_slope hm' hz hq hu hx' hy']
  have h4 := (mul_pos hd (h2.trans h3)).trans_eq ey
  rw [lt_div_iff₀ (sub_pos.mpr h1),zero_mul,sub_pos] at h4
  exact h.2.not_ge h4.le

/-- Quantitative endpoint comparison on the entire one-small-coordinate path. -/
theorem path_stability (he : Even m) (hm : 2 ≤ m) (hp : 2 < p) (hu : p < 3)
    (ht : t ∈ Icc (0:ℝ) 1) :
    path m p t ≤ max (moment (flat m) p - (p-2)*(t^2/(40000*(m:ℝ)^2)))
      (moment (flat (m+1)) p - (p-2)*((1-t)^2/(40000*(m:ℝ)^2))) := by
  let z := (2*t-1)/4
  have h := corrected_bound he hm (sub_pos.mpr hp) (by linarith)
    (show -(1/4) ≤ z by unfold z;linarith [ht.1]) ht
  have h0 : tilt z 0 = 0 := by simp [tilt]
  have h1 : tilt z 1 = z := by simp [tilt];ring
  have ht' : tilt z t = t^2/4 := by unfold tilt z;ring
  unfold corrected at h
  rw [sub_add_cancel,path_zero (by omega),path_one,h0,h1,ht'] at h
  rw [← le_sub_iff_add_le,← max_sub_sub_right] at h
  apply h.trans_eq
  congr 1
  · field_simp;ring
  · unfold z;field_simp;ring

end EK.Lattice
