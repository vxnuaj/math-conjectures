import Covering.Gauss
import Covering.Uniform
import Covering.Interval

/-! The solution of Stein's equation for a half-line. We assign the
left derivative at the cutoff, without assuming differentiability there. -/
open Real Filter Set Topology
noncomputable section
namespace Covers.Gauss
open Law

def sol (a x : ℝ) := min (Φ x * (1 - Φ a)) (Φ a * (1 - Φ x)) / φ x

def slope (a x : ℝ) := x * sol a x + step x a - Φ a

lemma sol_cont (a : ℝ) : Continuous (sol a) :=
  ((continuous.mul (continuous_const.sub (continuous_const (y := Φ a)))).min
    (continuous_const.mul (continuous_const.sub continuous))).div
    (continuous_iff_continuousAt.mpr fun t => (deriv_φ t).continuousAt) (fun t => (pos t).ne')

lemma sol_left {a x : ℝ} (h : x ≤ a) : sol a x = Φ x * (1-Φ a) / φ x := by
  rw [sol, min_eq_left (by linarith [strict.monotone h])]

lemma sol_right {a x : ℝ} (h : a ≤ x) : sol a x = Φ a * (1-Φ x) / φ x := by
  rw [sol, min_eq_right (by linarith [strict.monotone h])]

lemma sol_deriv {a x : ℝ} (h : x ≠ a) : HasDerivAt (sol a) (slope a x) x := by
  have hp := (pos x).ne'
  rcases lt_or_gt_of_ne h with hl|hr
  · have hh := ((deriv_Φ x).mul_const (1-Φ a)).div (deriv_φ x) hp
    apply HasDerivAt.congr_of_eventuallyEq (f := (fun t => Φ t * (1-Φ a)) / φ)
    · rw [slope, step, if_pos hl.le, sol_left hl.le]
      convert hh using 1 <;> try rfl
      field_simp
      ring
    filter_upwards [Iio_mem_nhds hl] with t ht
    exact sol_left (le_of_lt ht)
  have hh := (((deriv_Φ x).const_sub 1).const_mul (Φ a)).div (deriv_φ x) hp
  apply HasDerivAt.congr_of_eventuallyEq (f := (fun t => Φ a * (1-Φ t)) / φ)
  · rw [slope, step, if_neg (not_le.mpr hr), sol_right hr.le]
    convert hh using 1 <;> try rfl
    field_simp
    ring
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact sol_right (le_of_lt ht)

lemma sol_nn (a x : ℝ) : 0 ≤ sol a x := by
  have ha := mem a
  have hx := mem x
  exact div_nonneg (le_min (mul_nonneg hx.1.le (sub_nonneg.mpr ha.2.le))
    (mul_nonneg ha.1.le (sub_nonneg.mpr hx.2.le))) (pos _).le

lemma sol_tails (a x : ℝ) :
    sol a x * φ x ≤ Φ x ∧ sol a x * φ x ≤ 1 - Φ x := by
  rw [sol, div_mul_cancel₀ _ (pos _).ne']
  have ha := mem a
  have hx := mem x
  exact ⟨(min_le_left ..).trans (mul_le_of_le_one_right hx.1.le (by linarith [ha.1])),
    (min_le_right ..).trans (mul_le_of_le_one_left (by linarith [hx.2]) ha.2.le)⟩

lemma mul_sol (a x : ℝ) : |x * sol a x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (sol_nn ..)]
  apply le_of_mul_le_mul_right _ (pos x)
  rw [mul_assoc, one_mul]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_left (sol_tails a x).2 h).trans (mills x)
  rw [abs_of_nonpos h]
  exact (mul_le_mul_of_nonneg_left (sol_tails a x).1 (by linarith)).trans (lower_mills x)

lemma slope_bound (a x : ℝ) : |slope a x| ≤ 2 := by
  have h := abs_le.mp (mul_sol a x)
  have hy := mem a
  unfold slope step
  split <;> rw [abs_le] <;> constructor <;> linarith [hy.1,hy.2]

def solBound := 1 + 1 / φ 1

lemma solBound_ge : 1 ≤ solBound := le_add_of_nonneg_right (one_div_pos.mpr (pos _)).le

lemma sol_bound (a x : ℝ) : |sol a x| ≤ solBound := by
  by_cases hx : |x| ≤ 1
  · have hp : φ 1 ≤ φ x := by
      unfold φ kernel
      apply div_le_div_of_nonneg_right _ Z_pos.le
      rw [exp_le_exp]
      nlinarith [sq_abs x, abs_nonneg x]
    rw [abs_of_nonneg (sol_nn ..)]
    apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) :
      1 / φ 1 ≤ solBound)
    rw [le_div_iff₀ (pos _)]
    exact (mul_le_mul_of_nonneg_left hp (sol_nn ..)).trans ((sol_tails a x).1.trans (mem x).2.le)
  have h := mul_sol a x
  rw [abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_of_not_ge hx)).trans (h.trans solBound_ge)

private lemma segment {a x y d B : ℝ} (h : x ≤ y) (ha : y ≤ a ∨ a ≤ x)
    (hd : ∀ t ∈ Icc x y, |slope a t - d| ≤ B) :
    |sol a y - sol a x - (y-x)*d| ≤ (y-x)*B := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (sol a) (slope a) h
    (sol_cont a).continuousOn fun t ht => sol_deriv (by rcases ha with hl|hr <;>
      linarith [ht.1,ht.2])
  have hh := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [← hh, mul_comm (slope ..), ← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_left (hd t ⟨ht.1.le,ht.2.le⟩) (sub_nonneg.mpr h.le)

private lemma segment_all {a x y d B : ℝ} (h : x ≤ y)
    (hd : ∀ t ∈ Icc x y, |slope a t - d| ≤ B) :
    |sol a y - sol a x - (y-x)*d| ≤ (y-x)*B := by
  by_cases ha : y ≤ a ∨ a ≤ x
  · exact segment h ha hd
  push Not at ha
  have hu := segment ha.1.le (a := a) (Or.inr le_rfl)
    (fun t ht => hd t ⟨ha.2.le.trans ht.1,ht.2⟩)
  have hl := segment ha.2.le (a := a) (Or.inl le_rfl)
    (fun t ht => hd t ⟨ht.1,ht.2.trans ha.1.le⟩)
  rw [abs_le] at hu hl ⊢
  constructor <;> linarith

lemma linear {a x y d B : ℝ} (hd : ∀ t, |t-x| ≤ |y-x| → |slope a t - d| ≤ B) :
    |sol a y - sol a x - (y-x)*d| ≤ |y-x| *B := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
    exact segment_all h fun t ht => hd t (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2])
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at *
  have hh := segment_all h (a := a) (d := d) (B := B)
    (fun t ht => hd t (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]))
  rw [abs_le] at hh ⊢
  constructor <;> linarith

lemma sol_lip (a x y : ℝ) : |sol a y - sol a x| ≤ |y-x| *2 := by
  simpa using linear (a := a) (x := x) (y := y) (d := 0) (B := 2)
    (fun t _ => by simpa using slope_bound a t)

def oscillation (a M t : ℝ) := solBound * M + 2 * M * |t| + inside M (t-a)

lemma slope_diff {M t y : ℝ} (a : ℝ) (h : |y - t| ≤ M) :
    |slope a y - slope a t| ≤ oscillation a M t := by
  have hx := abs_le.mp h
  have hs : |step y a - step t a| ≤ inside M (t-a) := by
    unfold step inside
    split_ifs <;> simp_all only [sub_self,abs_zero,sub_zero,abs_one,zero_sub,abs_neg]
      <;> first | linarith | (rw [abs_le] at *; grind)
  have h₁ : |(y-t)*sol a y| ≤ solBound * M := by
    rw [abs_mul, mul_comm solBound]
    exact mul_le_mul h (sol_bound ..) (abs_nonneg _) ((abs_nonneg _).trans h)
  have h₂ : |t * (sol a y - sol a t)| ≤ 2 * M * |t| := by
    rw [abs_mul, mul_comm (2 * M)]
    exact mul_le_mul_of_nonneg_left ((sol_lip ..).trans (by linarith)) (abs_nonneg _)
  rw [abs_le] at hs h₁ h₂ ⊢
  unfold oscillation slope
  constructor <;> linarith

lemma stein_error {M x : ℝ} (a t : ℝ) (hx : |x| ≤ M) :
    |x * sol a (x+t) - x * sol a t - x^2 * slope a t| ≤ x^2 * oscillation a M t := by
  have h := linear (a := a) (x := t) (y := x+t) (d := slope a t)
    (B := oscillation a M t) fun _ hu => slope_diff a (hu.trans (by simpa using hx))
  rw [add_sub_cancel_right] at h
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg x)
  rw [← abs_mul, ← mul_assoc, ← sq, sq_abs] at hh
  rw [show x * sol a (x+t) - x * sol a t - x^2 * slope a t =
      x * (sol a (x+t) - sol a t - x * slope a t) by ring]
  exact hh
end Covers.Gauss
