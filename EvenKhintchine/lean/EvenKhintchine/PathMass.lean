import EvenKhintchine.LatticeCrossing
import EvenKhintchine.Divided

noncomputable section
namespace EK.Lattice
open Real Set Cube
variable {m : ℕ} {k q : ℝ}

theorem small_power (x : ℝ) (hq : 0 < q) (hu : q ≤ 1) :
    (1/4)*x^2-(1/16)*x^4 ≤ |x|^q := by
  rcases le_or_gt |x| 1 with h|h
  · have hh := rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg x) h
      (by linarith : q ≤ 2) (fun _ => by norm_num)
    rw [rpow_two,sq_abs] at hh
    linarith only [hh,sq_nonneg x,show 0 ≤ x^4 by positivity]
  linarith only [one_le_rpow h.le hq.le,sq_nonneg (x^2-2)]

theorem small_moment (a : Fin m → ℝ) (ha : ∑ i,a i^2 = 1) (hq : 0 < q) (hu : q ≤ 1) :
    1/16 ≤ moment a q := by
  have hh := avg_mono (fun s => small_power (value a s) hq hu)
  rw [avg_sub,avg_mul,avg_mul,avg_sq,avg_fourth,energy,ha] at hh
  change (1:ℝ)/16 ≤ avg (fun s => |value a s|^q)
  linarith only [hh, show 0 ≤ ∑ i,a i^4 by positivity]

theorem off_lower (he : Even m) (hm : 0 < m) (hq : 0 < q) (hu : q ≤ 1) :
    (m:ℝ)^(q/2)/16 ≤ off m (fun k => k^q) := by
  have hh := raw_moment hm (q-2)
  rw [sub_add_cancel,show r (q-2)=q/2 by unfold r;ring] at hh
  rw [← raw_off he hq,hh,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (small_moment _ (flat_unit hm) hq hu) (by positivity)

theorem bound_curvature (hk : 2 ≤ k) (hq : 0 < q) (hu : q ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (k-1) (k+1)) :
    (q/2)*k^q ≤ k*(1+q)*(q*x^(q-1)) := by
  have hh : 0 < k := by linarith
  have h0 : 0 < x := by linarith [hx.1]
  have h1 := rpow_le_rpow_of_nonpos h0 (by linarith [hx.2] : x ≤ 2*k)
    (by linarith : q-1 ≤ 0)
  rw [rpow_sub_one (by positivity),mul_rpow (by norm_num) hh.le] at h1
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right (one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hq.le)
    (by positivity : 0 ≤ k^q)
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hq.le
  linarith only [h3,show 0 ≤ k*q^2*x^(q-1) by positivity]

end EK.Lattice
