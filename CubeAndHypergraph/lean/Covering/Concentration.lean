import Covering.Interval
/-! Concentration on short intervals for independent sums with variance one. -/

open Real Finset
noncomputable section
namespace Covers.Law
variable {X : Type} [Fintype X] (P : Law X)

theorem abs_avg (f : X → ℝ) : |P.avg f| ≤ P.avg fun x => |f x| := by
  unfold avg
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (P.nonneg i)]

theorem abs_one {f : X → ℝ} (h : P.avg (fun x => f x ^ 2) ≤ 1) :
    P.avg (fun x => |f x|) ≤ 1 := by nlinarith [P.abs_sq f]

theorem abs_avg_le {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |P.avg f| ≤ P.avg g := (abs_avg ..).trans (P.mono h)

private lemma point {M x : ℝ} (hx : |x| ≤ M) (a t : ℝ) :
    x^2 * inside (3*M) (t-a) ≤
      x * clip (4*M) (x+t-a) - x * clip (4*M) (t-a) := by
  unfold inside
  split
  next h =>
    have hn : |x+t-a| ≤ 4*M := by
      rw [add_sub_assoc]
      exact (abs_add_le ..).trans (by linarith)
    have e (z) (hz : |z| ≤ 4*M) : clip (4*M) z = z := by
      rw [clip, min_eq_right (abs_le.mp hz).2, max_eq_right (abs_le.mp hz).1]
    rw [e _ hn, e _ (by linarith [abs_nonneg x])]
    exact le_of_eq (by ring)
  rw [mul_zero, ← mul_sub]
  have hmono : Monotone (clip (4*M)) :=
    fun _ _ hu => max_le_max le_rfl (min_le_min le_rfl hu)
  rcases le_total 0 x with h|h
  · exact mul_nonneg h (sub_nonneg.mpr (hmono (by linarith)))
  exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (hmono (by linarith)))

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
    (Q : ∀ i, Law (Ω i)) (Y : ∀ i, Ω i → ℝ)
    (h0 : ∀ i, (Q i).avg (Y i) = 0) {M : ℝ} (hb : ∀ i a, |Y i a| ≤ M)
    (hv : variance Q Y = 1)

include hb
lemma enclose (a : ℝ) (i : I) :
    (joint Q).avg (fun w => inside M (rest Y i w - a)) ≤
      (joint Q).avg (fun w => inside (2*M) (totalSum Y w - a)) := by
  apply mono
  intro w
  by_cases h : |rest Y i w - a| ≤ M
  · have hh : |totalSum Y w - a| ≤ 2*M := by
      rw [split_sum Y i, add_sub_assoc]
      exact (abs_add_le ..).trans (by linarith [hb i (w i)])
    simp [inside,h,hh]
  rw [inside, if_neg h]
  exact inside_nn .. 

include h0
private lemma each (a : ℝ) (i : I) :
    (Q i).avg (fun x => Y i x ^ 2) *
      (joint Q).avg (fun w => inside (2*M) (totalSum Y w - a)) ≤
    (joint Q).avg (fun w => Y i (w i) * clip (4*M) (totalSum Y w - a)) := by
  have hq : (joint Q).avg (fun w => inside (2*M) (totalSum Y w - a)) ≤
      (joint Q).avg (fun w => inside (3*M) (rest Y i w - a)) := by
    apply mono
    intro w
    by_cases h : |totalSum Y w - a| ≤ 2*M
    · have hh : |rest Y i w - a| ≤ 3*M := by
        rw [split_sum Y i,abs_le] at h
        rw [abs_le]
        constructor <;> linarith [abs_le.mp (hb i (w i))]
      simp [inside,h,hh]
    rw [inside, if_neg h]
    exact inside_nn ..
  apply (mul_le_mul_of_nonneg_left hq ((Q i).nn fun _ => sq_nonneg _)).trans
  have h := (joint Q).mono
    (f := fun w => Y i (w i)^2 * inside (3*M) (rest Y i w - a))
    (g := fun w => Y i (w i) * clip (4*M) (totalSum Y w - a) -
      Y i (w i) * clip (4*M) (rest Y i w - a)) fun w => by
      rw [split_sum Y i]; exact point (hb i _) _ _
  rwa [factor Q i (fun x => Y i x ^ 2) (fun w => inside (3*M) (rest Y i w - a))
    (fun _ _ => by rw [update_rest]), sub,
    factor Q i (Y i) (fun w => clip (4*M) (rest Y i w - a))
      (fun _ _ => by rw [update_rest]), h0, zero_mul, sub_zero] at h

include hv
theorem concentration (hm : 0 ≤ M) (a : ℝ) :
    (joint Q).avg (fun w => inside (2*M) (totalSum Y w - a)) ≤ 4*M := by
  calc
    _ = ∑ i, (Q i).avg (fun x => Y i x ^ 2) *
        (joint Q).avg (fun w => inside (2*M) (totalSum Y w - a)) := by
      rw [← sum_mul]
      exact (congrArg (fun t => t * _) hv).trans (one_mul _) |>.symm
    _ ≤ ∑ i, (joint Q).avg (fun w => Y i (w i) * clip (4*M) (totalSum Y w - a)) :=
      sum_le_sum fun i _ => each Q Y h0 hb a i
    _ ≤ 4*M * (joint Q).avg (fun w => |totalSum Y w|) := by
      rw [← sum_avg (joint Q) (fun i w => Y i (w i) * clip (4*M) (totalSum Y w-a)), ← smul]
      apply mono
      intro w
      rw [← sum_mul]
      have h : |clip (4*M) (totalSum Y w - a)| ≤ 4*M := abs_le.mpr
        ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
      apply (le_abs_self _).trans
      rw [abs_mul,mul_comm (4*M)]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((joint Q).abs_one ((moment Q Y h0).trans hv).le)
end Covers.Law
