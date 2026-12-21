import Covering.Extrema
import Covering.Universal

/-! Comparing the mixed optimum to the extreme variances at each
factor's maximum mean. A finite mean deficit pays for any gain in variance. -/
open Finset Real
noncomputable section
namespace Covers.Product

private lemma sqrt_step {v w c d : ℝ} (_hv : 0 ≤ v) (hw : 0 ≤ w)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : v - w ≤ c*d) :
    √v ≤ √w + √c*√d := by
  rw [sqrt_le_left (by positivity)]
  have he : (√c * √d)^2 = c*d := by rw [mul_pow,sq_sqrt hc,sq_sqrt hd]
  nlinarith [sq_sqrt hw, show 0 ≤ √w * (√c * √d) by positivity]

lemma trade {z v w c d : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : orient z v - orient z w ≤ c*d) :
    z * √v - z * √w ≤ d + c*z^2/4 := by
  have hh : |z| * (√c * √d) ≤ d + c*z^2/4 := by
    have he : (|z| * √c)^2 = z^2*c := by rw [mul_pow,sq_abs,sq_sqrt hc]
    nlinarith [sq_sqrt hd, sq_nonneg (2*√d - |z| * √c)]
  apply le_trans _ hh
  unfold orient at h
  split at h
  next hz =>
    rw [abs_of_nonneg hz]
    linarith [mul_le_mul_of_nonneg_left (sqrt_step hv hw hc hd h) hz]
  next hz =>
    rw [abs_of_neg (lt_of_not_ge hz)]
    have he := sqrt_step hw hv hc hd (by linarith)
    linarith [mul_le_mul_of_nonpos_left he (le_of_not_ge hz)]

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

def centerPoint := ∑ i, peak (A i)
def extremeVar (z : ℝ) := ∑ i, frontVar (A i) z
def reference (z : ℝ) := centerPoint A + z * √(extremeVar A z)

omit [DecidableEq I] in
lemma extremeVar_nn (z : ℝ) : 0 ≤ extremeVar A z :=
  sum_nonneg fun _ _ => frontVar_nn _ _

omit [Fintype W] [DecidableEq I] in
lemma moment_formula (f : I → W → W) :
    meanLog A f = ∑ i, mProfile (A i) (f i) ∧
      varLog A f = ∑ i, vProfile (A i) (f i) := ⟨rfl, rfl⟩

omit [DecidableEq I] in
lemma center_bound (f : I → W → W) (hf : valid A f) : meanLog A f ≤ centerPoint A :=
  sum_le_sum fun i _ => (peak_spec (A i)).2 (f i) (hf i)

omit [DecidableEq I] in
lemma total_charge {c : ℝ} (hc : ∀ i, penalty (A i) ≤ c) (z : ℝ) (f : I → W → W)
    (hf : valid A f) :
    orient z (varLog A f) - orient z (extremeVar A z) ≤ c * (centerPoint A - meanLog A f) := by
  have h (i) : orient z (vProfile (A i) (f i)) - orient z (frontVar (A i) z) ≤
      c * (peak (A i) - mProfile (A i) (f i)) :=
    (deficit (A i) z (hf i)).trans (mul_le_mul_of_nonneg_right (hc i)
      (sub_nonneg.mpr ((peak_spec (A i)).2 _ (hf i))))
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at hh
  rw [(moment_formula A f).2, extremeVar, centerPoint, (moment_formula A f).1]
  unfold orient at hh ⊢
  by_cases hz : 0 ≤ z
  · simpa [hz] using hh
  · simpa [hz] using hh

/-- The error is independent of the number and relative frequencies of the factors. -/
theorem envelope {c : ℝ} (hc : 0 ≤ c) (hpen : ∀ i, penalty (A i) ≤ c) (z : ℝ) :
    reference A z ≤ Q A z ∧ Q A z ≤ reference A z + c*z^2/4 := by
  constructor
  · let g := fun i => extreme (A i) z
    have hg : valid A g := fun i => (extreme_spec (A i) z).1
    have hm : centerPoint A = meanLog A g := by
      rw [centerPoint,(moment_formula A g).1]
      exact sum_congr rfl fun i _ => (extreme_spec (A i) z).2.1.symm
    rw [reference,hm]
    exact (Q_spec A z).2 g hg
  obtain ⟨f,hf,he⟩ := (Q_spec A z).1
  have h := trade (varLog_nn A f) (extremeVar_nn A z) hc
    (sub_nonneg.mpr (center_bound A f hf)) (total_charge A hpen z f hf)
  rw [← he,position,reference]
  linarith

open Gauss

theorem mixed_threshold {b R r t : ℕ} (hb : 2 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    (hd : 3 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    {c : ℝ} (hc : 0 ≤ c) (hpen : ∀ i, penalty (A i) ≤ c)
    (z : ℝ) (he : 28*slack (Fintype.card I) ≤ η z) :
    let w := fullShift b r (Fintype.card W) (Fintype.card I)
    (log t ≤ reference A z - C z * width b → efficiency A R t < Φ z) ∧
    (reference A z + c*z^2/4 + C z * width b + w ≤ log t → Φ z < efficiency A R t) := by
  obtain ⟨h₁,h₂⟩ := quantile_window A hb bound inj hr ht ht' hd hR z he
  obtain ⟨h₃,h₄⟩ := envelope A hc hpen z
  dsimp
  constructor
  · intro h; apply h₁; linarith
  intro h; apply h₂; linarith

variable {J : Type} [Fintype J] [Nonempty J] (G : J → Finset W)

theorem reference_power (d : ℕ) (z : ℝ) :
    reference (factors G d) z = d * peak G + z * √(frontVar G z) * √d := by
  simp [reference,centerPoint,extremeVar,factors,sqrt_mul (Nat.cast_nonneg _)]
  ring
end Covers.Product
