import Covering.Law

/-!
A fixed-width interval at the mean of a bounded sum. No hypothesis on
the size of the variance or on the spacing of the support is needed.
-/
open Finset Real
noncomputable section
namespace Covers.Law

def inside (M s : ℝ) : ℝ := if |s| ≤ M then 1 else 0
def clip (a s : ℝ) := max (-a) (min a s)
def direction (s : ℝ) : ℝ := if 0 ≤ s then 1 else -1

theorem inside_nn (M s : ℝ) : 0 ≤ inside M s := by unfold inside; split <;> simp
theorem inside_le (M s : ℝ) : inside M s ≤ 1 := by unfold inside; split <;> simp

private theorem clip_mul {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : s * clip a s ≤ a * |s| := by
  have h : |clip a s| ≤ a := abs_le.mpr
    ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm a]
  gcongr

private theorem clip_point {s t x M : ℝ} (hs : 0 < s) (hx : |x| ≤ M) (hm : M ≤ s) :
    x ^ 2 - x ^ 2 * t ^ 2 / (4 * s ^ 2) ≤
      x * clip (3 * s) (x + t) - x * clip (3 * s) t := by
  by_cases ht : |t| ≤ 2 * s
  · have h (u : ℝ) (hu : |u| ≤ 3 * s) : clip (3 * s) u = u := by
      rw [clip, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]
    rw [h _ ((abs_add_le x t).trans (by linarith)), h _ (by linarith)]
    have : 0 ≤ x ^ 2 * t ^ 2 / (4 * s ^ 2) := by positivity
    linarith
  have he : 4 * s ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
  have h : x ^ 2 ≤ x ^ 2 * t ^ 2 / (4 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    gcongr
  apply (sub_nonpos.mpr h).trans
  rw [← mul_sub]
  have hmono : Monotone (clip (3 * s)) := fun _ _ hu =>
    max_le_max le_rfl (min_le_min le_rfl hu)
  rcases le_total 0 x with h' | h'
  · exact mul_nonneg h' (sub_nonneg.mpr (hmono (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos h' (sub_nonpos.mpr (hmono (by linarith)))

private theorem dir_point {x M : ℝ} (hx : |x| ≤ M) (t : ℝ) :
    x * direction (x + t) - x * direction t ≤ 2 * (|x| * inside M t) := by
  have h := abs_le.mp hx
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  unfold inside direction
  split_ifs <;> first | linarith | (rw [abs_le] at *; grind)

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  (Q : ∀ i, Law (Ω i)) (Y : ∀ i, Ω i → ℝ)
  (h0 : ∀ i, (Q i).avg (Y i) = 0) {M : ℝ} (hb : ∀ i a, |Y i a| ≤ M)

omit [DecidableEq I] in
theorem dev_le :
    ∑ i, (Q i).avg (fun a => |Y i a|) ≤ √(Fintype.card I + 1 : ℝ) * √(variance Q Y) := by
  let m := fun i => (Q i).avg fun a => |Y i a|
  have h := sum_mul_le_sqrt_mul_sqrt univ (fun _ : I => 1) m
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  apply h.trans
  gcongr
  · linarith
  · exact sum_le_sum fun i _ => (Q i).abs_sq (Y i)

include h0 hb
private theorem clip_each {s : ℝ} (hs : 0 < s) (hv : variance Q Y = s ^ 2)
    (hm : M ≤ s) (i : I) :
    3 / 4 * (Q i).avg (fun a => Y i a ^ 2) ≤
      (joint Q).avg (fun w => Y i (w i) * clip (3 * s) (totalSum Y w)) := by
  let v := (Q i).avg (fun a => Y i a ^ 2)
  have hp : 0 ≤ v := (Q i).nn fun _ => sq_nonneg _
  have hj := (joint Q).mono (f := fun w => Y i (w i) ^ 2 -
      Y i (w i) ^ 2 * rest Y i w ^ 2 / (4 * s ^ 2))
    (g := fun w => Y i (w i) * clip (3 * s) (totalSum Y w) -
      Y i (w i) * clip (3 * s) (rest Y i w))
    fun w => by rw [split_sum Y i]; exact clip_point hs (hb i _) hm
  rw [sub, sub, div, marginal Q i (fun a => Y i a ^ 2),
    factor Q i (fun a => Y i a ^ 2) (fun w => rest Y i w ^ 2)
      (fun w a => by rw [update_rest]),
    factor Q i (Y i) (fun w => clip (3 * s) (rest Y i w))
      (fun w a => by rw [update_rest]),
    h0, zero_mul, sub_zero, rest_moment Q Y h0, hv] at hj
  apply le_trans _ hj
  change 3 / 4 * v ≤ v - v * (s ^ 2 - v) / (4 * s ^ 2)
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg v]

private theorem abs_lower {s : ℝ} (hs : 0 < s) (hv : variance Q Y = s ^ 2)
    (hm : M ≤ s) : s ≤ 4 * (joint Q).avg (fun w => |totalSum Y w|) := by
  have h : 3 / 4 * s ^ 2 ≤ 3 * s * (joint Q).avg (fun w => |totalSum Y w|) := by
    calc
      _ = 3 / 4 * variance Q Y := by rw [hv]
      _ ≤ ∑ i, (joint Q).avg (fun w => Y i (w i) * clip (3 * s) (totalSum Y w)) := by
        rw [variance, mul_sum]
        exact sum_le_sum fun i _ => clip_each Q Y h0 hb hs hv hm i
      _ ≤ _ := by
        rw [← sum_avg _ (fun i w => Y i (w i) * clip (3 * s) (totalSum Y w)), ← smul]
        apply mono
        intro w
        rw [← sum_mul]
        exact clip_mul (by positivity) (totalSum Y w)
  apply le_of_mul_le_mul_left _ hs
  linarith

private theorem dir_each (i : I) :
    (joint Q).avg (fun w => Y i (w i) * direction (totalSum Y w)) ≤
      2 * ((Q i).avg (fun a => |Y i a|) *
        (joint Q).avg (fun w => inside (2 * M) (totalSum Y w))) := by
  have hj := (joint Q).mono
    (f := fun w => Y i (w i) * direction (totalSum Y w) - Y i (w i) * direction (rest Y i w))
    (g := fun w => 2 * (|Y i (w i)| * inside M (rest Y i w)))
    fun w => by rw [split_sum Y i]; exact dir_point (hb i _) _
  rw [sub, smul, factor Q i (Y i) (fun w => direction (rest Y i w))
        (fun w a => by rw [update_rest]), h0, zero_mul, sub_zero,
      factor Q i (fun a => |Y i a|) (fun w => inside M (rest Y i w))
        (fun w a => by rw [update_rest])] at hj
  apply hj.trans
  have hn := (Q i).nn fun a => abs_nonneg (Y i a)
  gcongr
  apply mono
  intro w
  by_cases h : |rest Y i w| ≤ M
  · have hh : |totalSum Y w| ≤ 2 * M := by
      rw [split_sum Y i]
      exact (abs_add_le ..).trans (by linarith [hb i (w i)])
    simp [inside, h, hh]
  simpa [inside, h] using inside_nn (2 * M) (totalSum Y w)

private theorem abs_upper :
    (joint Q).avg (fun w => |totalSum Y w|) ≤
    2 * (√(Fintype.card I + 1 : ℝ) * √(variance Q Y)) *
      (joint Q).avg (fun w => inside (2 * M) (totalSum Y w)) := by
  let p := (joint Q).avg (fun w => inside (2 * M) (totalSum Y w))
  have hp : 0 ≤ p := (joint Q).nn fun w => inside_nn .. 
  calc
    _ = ∑ i, (joint Q).avg (fun w => Y i (w i) * direction (totalSum Y w)) := by
      rw [← sum_avg _ (fun i w => Y i (w i) * direction (totalSum Y w))]
      apply congr
      intro w
      rw [← sum_mul]
      change |totalSum Y w| = totalSum Y w * _
      unfold direction
      split
      · rw [abs_of_nonneg (by assumption), mul_one]
      · rw [abs_of_neg (by linarith), mul_neg_one]
    _ ≤ ∑ i, 2 * ((Q i).avg (fun a => |Y i a|) * p) :=
      sum_le_sum fun i _ => dir_each Q Y h0 hb i
    _ ≤ _ := by
      rw [← mul_sum, ← sum_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dev_le Q Y) (by norm_num)) hp

omit hb in
/-- A variance-sensitive Chebyshev bound for a central interval. -/
theorem central {R : ℝ} (hR : 0 < R) :
    1 - variance Q Y / R ^ 2 ≤ (joint Q).avg (fun w => inside R (totalSum Y w)) := by
  have h (s : ℝ) : 1 - s ^ 2 / R ^ 2 ≤ inside R s := by
    unfold inside
    split
    · exact sub_le_self _ (by positivity)
    · have : 1 ≤ s ^ 2 / R ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_abs s]
      linarith
  have hh := (joint Q).mono (f := fun w => 1 - totalSum Y w ^ 2 / R ^ 2)
    (g := fun w => inside R (totalSum Y w)) fun _ => h _
  rwa [sub, const, div, moment Q Y h0] at hh

/-- Uniform lower bound for the mass at distance at most twice the range bound.
The summands need neither identical distributions nor positive variance. -/
theorem small_ball (hm : 0 < M) :
    1 / (8 * √(Fintype.card I + 1 : ℝ)) ≤
      (joint Q).avg (fun w => inside (2 * M) (totalSum Y w)) := by
  by_cases hv : variance Q Y ≤ M ^ 2
  · apply le_trans _ (central Q Y h0 (R := 2 * M) (by positivity))
    have hh : variance Q Y / (2 * M) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hd : (1 : ℝ) ≤ √(Fintype.card I + 1 : ℝ) := by
      exact sqrt_one.symm.le.trans (sqrt_le_sqrt (le_add_of_nonneg_left (by positivity)))
    have : 1 / (8 * √(Fintype.card I + 1 : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  let s := √(variance Q Y)
  have he : variance Q Y = s ^ 2 := (sq_sqrt (var_nn Q Y)).symm
  have hs : M ≤ s := by
    have : 0 ≤ s := sqrt_nonneg _
    nlinarith
  have hp := hm.trans_le hs
  have ha := abs_lower Q Y h0 hb hp he hs
  have hb' := abs_upper Q Y h0 hb
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  dsimp [s] at *
  linarith

end Covers.Law
