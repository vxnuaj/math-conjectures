import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace EK
/-- Secant bound at six, with e a lower bound for the left slope magnitude. -/
theorem residual_six {s t e r l u v : ℝ}
    (hs : s < 6) (ht : 6 < t) (hl : (6-s)*e ≤ l-u)
    (hgap : u-v ≤ 75/10000) (htan : u-v ≤ 73/100000*(t-6))
    (he : 0 ≤ e) (he' : e ≤ 73/100000)
    (hr : (6-s)*(73/100000-e) + (1-e/(73/100000))*(75/10000) ≤ r) :
    0 ≤ (t-6)*(l-u)+(6-s)*(v-u)+(t-6)*(6-s)/(t-s)*r := by
  have hd : 0 < 6-s := by linarith
  have hz : 0 < t-6 := by linarith
  have h1 : u-v-e*(t-6) ≤ (1-e/(73/100000))*(75/10000) := by
    linarith only [mul_le_mul_of_nonneg_left hgap
       (show 0 ≤ 1-e/(73/100000) by linarith),mul_le_mul_of_nonneg_left htan he]
  have h2 : (t-s)*(u-v-e*(t-6)) ≤ (t-6)*r := by
    linarith only [mul_le_mul_of_nonneg_left h1 hz.le,
      mul_le_mul_of_nonneg_left htan hd.le,mul_le_mul_of_nonneg_left hr hz.le]
  rw [div_mul_eq_mul_div, ← neg_le_iff_add_nonneg, ← neg_div, div_le_iff₀ (by linarith : 0 < t-s)]
  linarith only [mul_le_mul_of_nonneg_left h2 hd.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (t-6)*(t-s) by
      exact mul_nonneg hz.le (by linarith))]

theorem chord_lift {s n t r l u m v : ℝ} (hs : s < 6) (hn : 6 ≤ n) (ht : n < t)
    (hr : 0 ≤ r) (chord : (t-6)*m ≤ (t-n)*u+(n-6)*v)
    (base : 0 ≤ (t-6)*(l-u)+(6-s)*(v-u)+(t-6)*(6-s)/(t-s)*r) :
    0 ≤ (t-n)*(l-m)+(n-s)*(v-m)+(t-n)*(n-s)/(t-s)*r := by
  have hst : 0 < t-s := by linarith
  have h6 : 0 < t-6 := by linarith
  have htn := sub_pos.mpr ht
  apply nonneg_of_mul_nonneg_left _ h6
  have h3 : 0 ≤ (t-n)*(t-6)*(n-6)*r/(t-s) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htn.le h6.le) (sub_nonneg.mpr hn)) hr) hst.le
  simp only [div_eq_mul_inv] at base h3 ⊢
  linarith only [mul_nonneg htn.le base,mul_le_mul_of_nonneg_left chord hst.le,h3]

theorem small_pair {s n t r l u m v : ℝ} (hs : 17/10 ≤ s) (hs' : s < 3)
    (hn : 6 ≤ n) (ht : n < t)
    (hl : u ≤ l) (hl' : 22/10 ≤ s → u+182/100000 ≤ l)
    (hu : u ≤ 75/10000) (hv : 0 ≤ v) (htan : u-v ≤ 73/100000*(t-6))
    (chord : (t-6)*m ≤ (t-n)*u+(n-6)*v)
    (hr : s ≤ 22/10 → 11/1000 ≤ r) (hr' : 22/10 ≤ s → 4/1000 ≤ r) :
    0 ≤ (t-n)*(l-m)+(n-s)*(v-m)+(t-n)*(n-s)/(t-s)*r := by
  rcases le_total s (22/10) with h|h
  · apply chord_lift (by linarith) hn ht (by linarith [hr h]) chord
    exact residual_six (e:=0) (by linarith) (by linarith) (by linarith)
      (by linarith) htan (by norm_num) (by norm_num) (by linarith [hr h])
  · apply chord_lift (by linarith) hn ht (by linarith [hr' h]) chord
    exact residual_six (e:=47/100000) (by linarith) (by linarith) (by linarith [hl' h])
      (by linarith) htan (by norm_num) (by norm_num) (by linarith [hr' h])

theorem tangent_pair {s n t r l m v d : ℝ} (hs : s < n) (ht : n < t)
    (hr : 0 ≤ r) (hl : m+d*(s-n) ≤ l) (hv : m+d*(t-n) ≤ v) :
    0 ≤ (t-n)*(l-m)+(n-s)*(v-m)+(t-n)*(n-s)/(t-s)*r := by
  have h1 := sub_pos.mpr ht
  have h2 := sub_pos.mpr hs
  have h3 := sub_pos.mpr (hs.trans ht)
  apply add_nonneg _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hl h1.le, mul_le_mul_of_nonneg_left hv h2.le]
end EK
