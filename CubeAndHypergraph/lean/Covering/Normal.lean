import Covering.Stein
import Covering.Concentration

/-! Explicit normal approximation for a sum of independent bounded finite
random variables. We use the classical leave-one-out argument. -/
open Finset Real
noncomputable section
namespace Covers.Gauss
open Law

def errorConst := 2 * (solBound + 6)

lemma err_pos : 0 < errorConst := by unfold errorConst; linarith [solBound_ge]

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
    (Q : ∀ i, Law (Ω i)) (Y : ∀ i, Ω i → ℝ)
    (h0 : ∀ i, (Q i).avg (Y i) = 0) {M : ℝ} (hb : ∀ i a, |Y i a| ≤ M)
    (hv : variance Q Y = 1) (hm : 0 ≤ M)

include h0 hb hv hm
private lemma mean_error (a : ℝ) (i : I) :
    (joint Q).avg (fun w => oscillation a M (rest Y i w)) ≤ (solBound + 6)*M := by
  have hsmall := (enclose Q Y hb a i).trans (concentration Q Y h0 hb hv hm a)
  have hv' := rest_moment Q Y h0 i
  have h : (joint Q).avg (fun w => |rest Y i w|) ≤ 1 := by
    apply Law.abs_one
    rw [hv', hv]
    exact sub_le_self _ ((Q i).nn fun _ => sq_nonneg _)
  unfold oscillation
  rw [Law.add, Law.add, Law.const, Law.smul]
  nlinarith

private lemma one_coordinate (a : ℝ) (i : I) :
    |(joint Q).avg (fun w => Y i (w i) * sol a (totalSum Y w)) -
      (Q i).avg (fun x => Y i x^2) * (joint Q).avg (fun w => slope a (totalSum Y w))| ≤
      (Q i).avg (fun x => Y i x^2) * (errorConst * M) := by
  let P := joint Q
  let v := (Q i).avg (fun x => Y i x^2)
  have hp : 0 ≤ v := (Q i).nn fun _ => sq_nonneg _
  have hdiff : |P.avg (fun w => slope a (rest Y i w)) -
      P.avg (fun w => slope a (totalSum Y w))| ≤ (solBound + 6)*M := by
    rw [abs_sub_comm, ← Law.sub]
    apply le_trans _ (mean_error Q Y h0 hb hv hm a i)
    apply abs_avg_le
    intro w
    apply slope_diff
    rw [split_sum Y i,add_sub_cancel_right]
    exact hb i _
  have h : |P.avg (fun w => Y i (w i) * sol a (totalSum Y w)) -
      v * P.avg (fun w => slope a (rest Y i w))| ≤ v * ((solBound + 6)*M) := by
    have h' := P.abs_avg_le
      (f := fun w => Y i (w i) * sol a (totalSum Y w) -
        Y i (w i) * sol a (rest Y i w) - Y i (w i)^2 * slope a (rest Y i w))
      (g := fun w => Y i (w i)^2 * oscillation a M (rest Y i w))
      fun w => by rw [split_sum Y i]; exact stein_error a _ (hb i _)
    dsimp [P] at h'
    rw [Law.sub, Law.sub, factor Q i (Y i) (fun w => sol a (rest Y i w))
        (fun _ _ => by rw [update_rest]), h0, zero_mul, sub_zero,
      factor Q i (fun x => Y i x^2) (fun w => slope a (rest Y i w))
        (fun _ _ => by rw [update_rest]),
      factor Q i (fun x => Y i x^2) (fun w => oscillation a M (rest Y i w))
        (fun _ _ => by rw [update_rest])] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (mean_error Q Y h0 hb hv hm a i) hp)
  have hh := mul_le_mul_of_nonneg_left hdiff hp
  rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp, mul_sub] at hh
  apply (abs_sub_le _ (v * P.avg (fun w => slope a (rest Y i w))) _).trans
  apply (add_le_add h hh).trans
  unfold errorConst
  dsimp [v]
  exact le_of_eq (by ring)

/-- Berry--Esseen with a bound by the largest range, for unit variance. -/
theorem unit_normal (a : ℝ) :
    |(joint Q).cdf (totalSum Y) a - Φ a| ≤ errorConst * M := by
  let P := joint Q
  have h : |P.avg (fun w => totalSum Y w * sol a (totalSum Y w)) -
      P.avg (fun w => slope a (totalSum Y w))| ≤ errorConst * M := by
    have he : P.avg (fun w => totalSum Y w * sol a (totalSum Y w)) =
        ∑ i, P.avg (fun w => Y i (w i) * sol a (totalSum Y w)) := by
      rw [← sum_avg P (fun i w => Y i (w i) * sol a (totalSum Y w))]
      exact P.congr fun w => by rw [← sum_mul]; rfl
    have hu : P.avg (fun w => slope a (totalSum Y w)) =
        ∑ i, (Q i).avg (fun x => Y i x^2) * P.avg (fun w => slope a (totalSum Y w)) := by
      rw [← sum_mul, ← variance, hv, one_mul]
    rw [he, hu, ← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun i _ => one_coordinate Q Y h0 hb hv hm a i).trans
    rw [← sum_mul, ← variance, hv, one_mul]
  unfold slope at h
  rw [Law.sub, Law.add, Law.const] at h
  unfold cdf
  dsimp [P] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith
end Covers.Gauss

namespace Covers.Gauss
open Law
variable {I : Type} [Fintype I] [DecidableEq I] (Ω : I → Type)
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (Y : ∀ i, Ω i → ℝ)

/-- The approximation includes the whole point mass at the right endpoint. -/
theorem finite_normal {s M : ℝ} (hs : 0 < s) (hv : σsq Ω Y = s^2) (hm : 0 ≤ M)
    (hb : ∀ i a, Y i a ∈ Set.Icc 0 M) (a : ℝ) :
    |(flat (∀ i, Ω i)).cdf (totalSum Y) a - Φ ((a - μ Ω Y)/s)| ≤ errorConst * M / s := by
  let Q := fun i => flat (Ω i)
  let X := fun i (x : Ω i) => center Ω Y i x / s
  have h0 : ∀ i, (Q i).avg (X i) = 0 := by
    intro i
    unfold Q X
    rw [Law.div, center_mean, zero_div]
  have h' (i) (x) : |X i x| ≤ M/s := by
    unfold X
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (center_bounded Ω Y hb i x) hs.le
  have hv' : variance Q X = 1 := by
    have hh : variance Q X = σsq Ω Y * (s^2)⁻¹ := by
      unfold σsq variance X
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [div_pow]
      rw [Law.div, div_eq_mul_inv]
    rw [hh, hv, mul_inv_cancel₀ (by positivity)]
  have hc : (flat (∀ i, Ω i)).cdf (totalSum Y) a =
      (joint Q).cdf (totalSum X) ((a - μ Ω Y)/s) := by
    rw [flat_prod]
    apply Law.congr
    intro w
    have ht : totalSum X w = (totalSum Y w - μ Ω Y)/s := by
      rw [← total_center]
      simp only [totalSum, X, div_eq_mul_inv, sum_mul]
    rw [ht]
    simp [step, div_le_div_iff_of_pos_right hs]
  rw [hc, mul_div_assoc]
  exact unit_normal Q X h0 h' hv' (div_nonneg hm hs.le) _
end Covers.Gauss
