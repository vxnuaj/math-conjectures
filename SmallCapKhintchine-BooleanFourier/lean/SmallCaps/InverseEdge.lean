import SmallCaps.InverseEnvelope

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

/-! No Fourier peak can sit far to the left of π.
Use the sine dissipation directly in place of a nearest-point map. -/
theorem arc_bound (hx : 0 ≤ x) (hu : x ≤ π/2) : x ≤ 2*|sin x| := by
  have he := mul_le_sin hx hu
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at he
  linarith only [he,mul_le_mul (le_abs_self (sin x)) pi_lt_four.le pi_pos.le (abs_nonneg _),hx]

theorem edge_one (hx : 0 ≤ x) (ht : 1/2 ≤ t) :
    (π-t*x)*x^2 ≤ 16*(x+x^2)*|sin (x*t)| := by
  have ht' : 0 < t := by linarith
  rcases le_total (x*t) (π/2) with h|h
  · have hh := arc_bound (by positivity) h
    have he : x ≤ 4*|sin (x*t)| := by
      linarith only [hh,mul_le_mul_of_nonneg_left ht hx]
    have hp : (π-t*x)*x^2 ≤ 4*x^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [pi_lt_four,mul_nonneg ht'.le hx]
    linarith only [hp,mul_le_mul_of_nonneg_right he hx,
      mul_nonneg (sq_nonneg x) (abs_nonneg (sin (x*t)))]
  have hh : π-x*t ≤ 2*|sin (x*t)| := by
    rcases le_total (x*t) π with h1|h1
    · simpa only [sin_pi_sub] using arc_bound (sub_nonneg.mpr h1)
        (show π-x*t ≤ π/2 by linarith)
    linarith only [h1,abs_nonneg (sin (x*t))]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x),
    mul_nonneg (sq_nonneg x) (abs_nonneg (sin (x*t))),mul_nonneg hx (abs_nonneg (sin (x*t)))]

theorem edge_atom (x : ℝ) (ht : 1/2 ≤ t) :
    (π-t)*x^2 ≤ t/2*(x^4-x^2) + 16*((|x| +x^2)*|sin (x*t)|) := by
  have hh := edge_one (abs_nonneg x) ht
  have he : |sin (|x| * t)| = |sin (x*t)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,sin_neg,abs_neg]
  rw [he,sq_abs] at hh
  have hg := mul_nonneg (show 0 ≤ t*x^2 from mul_nonneg (by linarith) (sq_nonneg _))
    (sq_nonneg (|x| -1))
  rw [sub_sq,sq_abs] at hg
  linarith only [hh,hg]

def charge (d : Vec n) (t : ℝ) := ∑ i, (|d i| +(d i)^2)*|sin (d i*t)|

theorem Row.charge_sq (H : Row d B) (t : ℝ) :
    (B*charge d t)^2 ≤ 6*diss d t := by
  have hh : ∑ i, (|d i| +(d i)^2)^2 ≤ 2*normSq d + 2*fourth d := by
    rw [normSq,fourth,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [sq_nonneg (|d i| -(d i)^2),sq_abs (d i)]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => |d i| +(d i)^2) (fun i => |sin (d i*t)|)
  simp only [sq_abs] at he
  have h1 : B^2*(∑ i, (|d i| +(d i)^2)^2) ≤ 6 := by
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg B),H.unit,H.four]
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg B))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _)

theorem Row.rim (H : Row d B) (ht : 1/2 ≤ t) (hu : t ≤ π) :
    ((π-t)/B)^2 ≤ 4096*(1+diss d t) := by
  have hp := H.pos
  have he := sum_le_sum (s := univ) fun i _ => edge_atom (d i) ht
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib] at he
  change (π-t)*normSq d ≤ t/2*(fourth d-normSq d)+16*charge d t at he
  have hh : (π-t)/B ≤ 8+16*(B*charge d t) := by
    have hf := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr H.high)
      (show 0 ≤ t/2 by linarith)
    have h1 : (π-t)*normSq d ≤ 8+16*charge d t := by linarith only [he,hf,hu,pi_lt_four]
    have h2 : (π-t)/B = B*((π-t)*normSq d) := by rw [H.mass]; field_simp
    rw [h2]
    linarith only [mul_le_mul_of_nonneg_left h1 hp.le,H.one]
  apply le_trans (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hu) hp.le) hh 2)
  have hd : 0 ≤ diss d t := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [sq_nonneg (8-16*(B*charge d t)),H.charge_sq t,hd]

end SmallCaps.QI

