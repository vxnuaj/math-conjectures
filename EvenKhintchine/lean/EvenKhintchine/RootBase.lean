import EvenKhintchine.RootConvex
import EvenKhintchine.RootGauss
import EvenKhintchine.RootDilate

noncomputable section
namespace EK.SqrtChord
open Real Set MeasureTheory Minor
variable {x y z d p a c : ℝ} {Q : ℝ → ℝ}

theorem cost_of_remainder (hQ : Major d c Q) (hx : 0 < x) (hs : 17/10 ≤ x^2)
    (h : x < y) (h' : y < z) {e : ℝ}
    (he : ∀ v : ℝ, 0 < v → 0 ≤ chord x y z (K d (x^2) v) (K d (y^2) v) (K d (z^2) v)
      + mass x y z * e * K d (y^2) v) :
    let R := F d (rest c Q)
    0 ≤ chord x y z (R (x^2)) (R (y^2)) (R (z^2)) + mass x y z * e * R (y^2) := by
  have hy := hx.trans h
  have hi := (split_minor hQ hs).1
  have hj := (split_minor hQ (hs.trans (pow_le_pow_left₀ hx.le h.le 2))).1
  have hk := (split_minor hQ (hs.trans (pow_le_pow_left₀ hx.le (h.trans h').le 2))).1
  let A := (hi.sub' hj).const_mul (z-y)
  let B := (hk.sub' hj).const_mul (y-x)
  dsimp only [chord,F]
  rw [← integral_sub hi hj,← integral_sub hk hj,← integral_const_mul,← integral_const_mul,
    ← integral_add A B,← integral_const_mul,← integral_add (A.fun_add B) (hj.const_mul _)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hr : 0 ≤ rest c Q v := sub_nonneg.mpr (hQ.lower v hv)
  have hh := mul_nonneg (he v hv) hr
  unfold chord at hh
  change 0 ≤ _
  linarith only [hh]

private theorem cost_of_minor (hd : 0 < d) (hx : 0 < x) (hs : 17/10 ≤ x^2)
    (h : x < y) (h' : y < z) (hy : y^2 = 6) :
    (y^2)^(-d) * chord x y z (L (x^2)) (L (y^2)) (L (z^2)) ≤
      chord x y z ((x^2)^(-d)*L (x^2)) ((y^2)^(-d)*L (y^2)) ((z^2)^(-d)*L (z^2)) := by
  have hy0 := hx.trans h
  have hz : 6 ≤ z^2 := by nlinarith
  have hk := power_kernel hd hx h h'
  have hl := mul_le_mul_of_nonneg_right hk (pos hz).le
  have hm := rpow_le_rpow_of_nonpos (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le h.le 2)
    (neg_nonpos.mpr hd.le)
  have hg := mul_nonneg (sub_nonneg.mpr h'.le) (mul_nonneg (sub_nonneg.mpr hm)
    (sub_nonneg.mpr (lower hs hz (pow_le_pow_left₀ hx.le (h.trans h').le 2))))
  unfold chord at *
  linarith only [hl,hg]

theorem raw_chord (hp : 2 < p) (hq : p < 3) (ha : 1 ≤ a)
    (hc : (2:ℝ)^(-delta p) ≤ c) (hQ : Major (delta p) c (scaled p a))
    (hx : 0 < x) (hs : 17/10 ≤ x^2) (h : x < y) (h' : y < z) (hy : y^2 = 6) :
    let f := F (delta p) (adj p)
    c*(6:ℝ)^(-delta p) * (chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z) ≤
    a * chord x y z (f (a*x^2)) (f (a*y^2)) (f (a*z^2)) := by
  have ha0 : 0 < a := by linarith
  have hy0 := hx.trans h
  have hz0 := hy0.trans h'
  have hs' := hs.trans (pow_le_pow_left₀ hx.le h.le 2)
  have ht := hs.trans (pow_le_pow_left₀ hx.le (h.trans h').le 2)
  have hm : 0 ≤ mass x y z :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hn : 0 ≤ mass x y z*tax x y z := mul_nonneg hm (by unfold tax; positivity)
  have hw : 0 < c*(6:ℝ)^(-delta p) := mul_pos hQ.hc (by positivity)
  let R := F (delta p) (rest c (scaled p a))
  have ht1 : 0 ≤ chord x y z (R (x^2)) (R (y^2)) (R (z^2)) +
      mass x y z * tax x y z * (14/1000*(c*(6:ℝ)^(-delta p))) := by
    rcases le_total (delta p) (1/16) with hd|hd
    · have hg := cost_of_remainder hQ hx hs h h' (e:=tax x y z)
        (fun v _ => kernel_error hQ.hd v hx h h')
      apply hg.trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hn
      have hu := physical_upper hp hd (show 6 ≤ a*y^2 by nlinarith)
      have hh := (split_minor hQ hs').2
      rw [(dilation hp hq ha hs').2] at hh
      have hf := mul_le_mul_of_nonneg_left hu ha0.le
      rw [hh,hy,show a*((31/30)/(10*(a*6))) = 31/1800 by field_simp;norm_num] at hf
      change F (delta p) (rest c (scaled p a)) (y^2) ≤ _
      rw [hy]
      have he : L 6 = 1027/140000 := by norm_num [L]
      rw [he] at hf
      linarith only [hf,scale_lower hd hc]
    have hg := cost_of_remainder hQ hx hs h h' (e:=0) (fun v _ => by
      simpa using strong_kernel hd v hx h h')
    simp only [mul_zero,zero_mul,add_zero] at hg
    exact add_nonneg hg (mul_nonneg hn (by positivity))
  have ht2 := mul_le_mul_of_nonneg_left (cost_of_minor hQ.hd hx hs h h' hy) hQ.hc.le
  have he {w : ℝ} (hw : 17/10 ≤ w) :
      a*F (delta p) (adj p) (a*w) = R w+c*w^(-delta p)*L w :=
    (dilation hp hq ha hw).2.symm.trans (split_minor hQ hw).2
  have hh := he hs'
  have heq : (6:ℝ)^(-delta p) = (y^2)^(-delta p) := by rw [hy]
  rw [heq] at ht1 ⊢
  dsimp only
  unfold chord at *
  linarith only [ht1,ht2,congrArg (fun t => (z-y)*t) (he hs),
    congrArg (fun t => (z-x)*t) hh,congrArg (fun t => (y-x)*t) (he ht)]

end EK.SqrtChord
