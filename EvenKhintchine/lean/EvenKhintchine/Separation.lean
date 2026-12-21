import EvenKhintchine.Reserve
import EvenKhintchine.DistGrid

noncomputable section
namespace EK.Cert
open MeasureTheory Real Set
variable {s t x : ℝ} {i l h b : ℕ}

private theorem gaussian (hx : 0 ≤ x) (hu : x ≤ π/2) :
    |cos x| ≤ exp (-(x^2)/2) := by
  let f := fun u : ℝ => cos u * exp (u^2/2)
  have hd (u : ℝ) : HasDerivAt f
      (-sin u * exp (u^2/2) + cos u * (exp (u^2/2)*u)) u := by
    convert! (hasDerivAt_cos u).mul ((((hasDerivAt_id' u).fun_pow 2).div_const 2).exp) using 1
    ring
  have hm : AntitoneOn f (Icc (0:ℝ) (π/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro u hu'
    rw [(hd u).deriv]
    have hh := lt_tan hu'.1 hu'.2
    rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [hu'.1,pi_pos],hu'.2⟩)] at hh
    linarith only [mul_lt_mul_of_pos_left hh (exp_pos (u^2/2))]
  have hh := hm (left_mem_Icc.mpr (by linarith [pi_pos])) ⟨hx,hu⟩ hx
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hu⟩),neg_div,
    exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa [f] using hh

private theorem trunc (x : ℝ) : exp (-(x^2)/4) ≤ (1+x^2/128)⁻¹^32 := by
  rw [show -(x^2)/4 = -(↑(32:ℕ)*(x^2/128)) by push_cast;ring,exp_neg,exp_nat_mul,
    inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀
    (by positivity) (by linarith [add_one_le_exp (x^2/128)]) _)

def point (i : ℕ) : ℝ := (i:ℝ)/40

private theorem exp_upper (i : ℕ) : exp (-(point i^2)/4) ≤ sc (upper i) := by
  apply le_trans (trunc _)
  apply le_trans _ (show sc (W*204800^32/(204800+i^2)^32+1) ≤ sc (upper i) from
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..)) (Nat.cast_nonneg _))
  apply le_trans _ (up _ _ (by positivity))
  unfold point W
  push_cast
  rw [show (1+(i/40:ℝ)^2/128) = (204800+i^2)/204800 by ring,inv_pow,div_pow]
  exact le_of_eq (by rw [inv_div,div_right_comm _ _ (1000000000:ℝ)];norm_num)

theorem sc_sub_le (a b : ℕ) : sc a-sc b ≤ sc (a-b) := by
  rcases le_total b a with h|h
  · exact (sc_sub h).symm.le
  · exact le_trans (sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
      (Nat.cast_nonneg _))) (sc_nn _)

private lemma point_up (i l : ℕ) (hl : 0 < l) :
    point i/(l/1000) ≤ sc (25*i*W/l+1) := by
  apply le_trans _ (up _ _ hl)
  unfold point W;push_cast;exact le_of_eq (by ring)

private lemma point_down (i l : ℕ) (hl : 0 < l) :
    sc (25*i*W/l) ≤ point i/(l/1000) := by
  apply le_trans (down _ _ hl) _
  unfold point W;push_cast;exact le_of_eq (by ring)

private theorem u_bound (ht : 6 ≤ t) (hx : point i ≤ x) (hy : x ≤ point (i+1)) :
    wave t x ≤ sc (upper i) := by
  have ht' : 0 < t := by linarith
  have hi : 0 ≤ point i := by unfold point; positivity
  have hx' := hi.trans hx
  have hu : 0 ≤ x/√t := by positivity
  unfold wave
  rcases le_or_gt (x/√t) (π/2) with h|h
  · apply le_trans (rpow_le_rpow (abs_nonneg _) (gaussian hu h) (by positivity))
    rw [← exp_mul,div_pow,sq_sqrt ht'.le,show -(x^2/t)/2*(t/2) = -(x^2)/4 by field_simp; ring]
    exact le_trans (exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ hi hx 2])) (exp_upper i)
  have ht6 : (2449:ℝ)/1000 ≤ √t := le_sqrt_of_sq_le (by linarith)
  have hd : x/√t ≤ point (i+1)/(2449/1000) := by gcongr;exact hx'.trans hy
  have hh := abs_cos_sub_cos_le (x/√t) (π/2)
  rw [cos_pi_div_two,sub_zero,abs_of_pos (sub_pos.mpr h)] at hh
  let c := 25*(i+1)*W/2449+1-1570000000
  have hc : |cos (x/√t)| ≤ sc c := by
    unfold c
    apply le_trans _ (sc_sub_le _ _)
    have he : sc 1570000000 = 157/100 := by norm_num [sc,W]
    rw [he]
    have h1 := point_up (i+1) 2449 (by decide)
    push_cast at h1
    linarith [pi_gt_d6]
  apply le_trans (rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) (abs_cos_le_one _)
    (show (↑(3:ℕ):ℝ) ≤ t/2 by push_cast;linarith) (by intro _ h';linarith))
  rw [rpow_natCast]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) hc 3)
  apply le_trans _ (show sc (c^3/W^2+1) ≤ sc (upper i) from
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) (Nat.cast_nonneg _))
  apply le_trans _ (up _ _ (by unfold W;positivity))
  unfold sc W;push_cast;exact le_of_eq (by ring)


structure Block (s : ℝ) (l h b : ℕ) : Prop where
  sl : 0 < l
  sh : 0 < h
  lb : l/1000 ≤ √s
  ub : √s ≤ h/1000
  power : s/2 ≤ b/10
  one : (1:ℝ) ≤ b/10
  pos : 0 < s

private theorem l_bound (hs : Block s l h b) (hx : point i ≤ x) (hy : x ≤ point (i+1)) :
    1 - (b:ℝ)/10*(sc (dst l h i)^2/2) ≤ wave s x := by
  have hl := hs.sl
  have hh := hs.sh
  have hs0 := hs.pos
  have hi : 0 ≤ point i := by unfold point;positivity
  have hx0 := hi.trans hx
  have ha : |x/√s - π| ≤ sc (dst l h i) := by
    apply abs_le.mpr
    constructor
    · have h1 : point i/(h/1000) ≤ x/√s := by gcongr;exact hs.ub
      have h2 : sc 3142000000-sc (25*i*W/h) ≤ sc (dst l h i) :=
        (sc_sub_le _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left ..))
          (Nat.cast_nonneg _))
      linarith [point_down i h hh,pi_lt_d6,show sc 3142000000 = 3142/1000 by norm_num [sc,W]]
    · have h1 : x/√s ≤ point (i+1)/(l/1000) := by
        have := hx0.trans hy
        gcongr;exact hs.lb
      have h2 : sc (25*(i+1)*W/l+1)-sc 3141000000 ≤ sc (dst l h i) :=
        (sc_sub_le _ _).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..))
          (Nat.cast_nonneg _))
      linarith [point_up (i+1) l hl,pi_gt_d6,
        show sc 3141000000 = 3141/1000 by norm_num [sc,W]]
  have hm := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hm
  have hc := one_sub_sq_div_two_le_cos (x:=x/√s-π)
  rw [cos_sub_pi] at hc
  have hd : -(sc (dst l h i)^2/2) ≤ |cos (x/√s)| - 1 := by
    linarith [neg_le_abs (cos (x/√s))]
  apply le_trans _ (rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg (cos (x/√s)))
    (abs_cos_le_one _) hs.power (by intro _ h';linarith [hs.one]))
  have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ |cos (x/√s)| - 1 by
    linarith [abs_nonneg (cos (x/√s))]) hs.one
  rw [add_sub_cancel] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left hd (show 0 ≤ (b:ℝ)/10 by positivity)]

theorem cell (hs : Block s l h b) (ht : 6 ≤ t) (hx : point i ≤ x) (hy : x ≤ point (i+1)) :
    sc (term l h b i) * point (i+1)^4 ≤ (wave s x-wave t x)^2 := by
  have h0 : sc (W-err l h b i)^2 ≤ (wave s x-wave t x)^2 := by
    rcases le_total W (err l h b i) with hle|hle
    · rw [Nat.sub_eq_zero_of_le hle];simp [sc];positivity
    apply pow_le_pow_left₀ (sc_nn _)
    rw [sc_sub hle,show sc W = 1 by norm_num [sc,W],err,sc_add]
    have he : (b:ℝ)/10*(sc (dst l h i)^2/2) ≤ sc (b*dst l h i ^2/(20*W)+1) := by
      apply le_trans _ (up _ _ (by unfold W; positivity))
      unfold sc W;push_cast;exact le_of_eq (by ring)
    linarith only [he,l_bound hs hx hy,u_bound ht hx hy]
  apply le_trans _ h0
  unfold term
  apply le_trans (mul_le_mul_of_nonneg_right (down _ _ (by unfold W;positivity))
    (show 0 ≤ point (i+1)^4 by positivity))
  unfold point sc
  generalize W-err l h b i = m
  unfold W
  push_cast
  apply le_of_eq
  field_simp
  ring
end EK.Cert
