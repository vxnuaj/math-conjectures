import Covering.Universal

/-! The necessary quantile bound requires neither a growth hypothesis
nor a lower bound on the number of factors. -/
open Real Finset
noncomputable section
namespace Covers.Product
open Law Gauss

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

omit [Fintype W] in
theorem exact_quantiles {b : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (f : I → W → W) (z : ℝ) :
    softF A f (position A z f - C z * width b) < Φ z ∧
    Φ z < F A f (position A z f + C z * width b) := by
  have hh (i : I) (j) : logs A f i j ∈ Set.Icc 0 (width b) :=
    width_bound _ (bound i) j
  have hv : σsq E (logs A f) = √(varLog A f) ^ 2 := (sq_sqrt (varLog_nn A f)).symm
  simpa only [mul_zero,add_zero,softF,F,position] using
    quantiles (flat (∀ i, E i)) (logMass A f) (μ := meanLog A f) (width_ge hb) z
      (sqrt_nonneg (varLog A f)) (e := 0) (by simpa using (η_pos z).le)
      (by simpa using (width_pos hb).le) ((var_total E (logs A f)).trans hv) fun h =>
        finite_normal E (logs A f) h hv (width_pos hb).le hh

theorem necessary {b R t : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i)) (z : ℝ)
    (h : log t ≤ Q A z - C z * width b) : efficiency A R t < Φ z := by
  obtain ⟨f,hf,hq⟩ := (Q_spec A z).1
  rw [← hq] at h
  exact lt_of_le_of_lt ((eff_upper A inj hr ht ht' f hf).trans
    ((flat _).soft_mono (logMass A f) h)) (exact_quantiles A hb bound f z).1

end Covers.Product
