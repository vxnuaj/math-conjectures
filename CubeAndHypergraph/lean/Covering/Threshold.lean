import Covering.WindowScale
import Covering.Quantile

/-!
At any fixed efficiency, the crossing of the true extremal density is
located by one maximum over proper colorings, even at zero variance.
-/
open Finset Real
noncomputable section
namespace Covers.Product
open Law Gauss Classical

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

def meanLog (f : I → W → W) := μ E (logs A f)
def varLog (f : I → W → W) := σsq E (logs A f)
def position (z : ℝ) (f : I → W → W) := meanLog A f + z * √(varLog A f)
def Q (z : ℝ) := position A z (Classical.choose (exists_max_image _ (position A z) (valid_ne A)))

omit [DecidableEq I] [Fintype W] in
lemma varLog_nn (f : I → W → W) : 0 ≤ varLog A f := var_nn .. 

lemma Q_spec (z : ℝ) :
    (∃ f, valid A f ∧ position A z f = Q A z) ∧
      ∀ f, valid A f → position A z f ≤ Q A z := by
  obtain ⟨h,hh⟩ := Classical.choose_spec (exists_max_image _ (position A z) (valid_ne A))
  exact ⟨⟨_,(mem_filter.mp h).2,rfl⟩,
    fun f hf => hh f (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

lemma width_ge {b : ℕ} (hb : 1 ≤ b) : 1 ≤ width b :=
  le_add_of_nonneg_left (log_nonneg (by exact_mod_cast hb))

lemma slack_var {d : ℕ} {M v : ℝ} (hm : 1 ≤ M) (h : v ≤ d*M^2) :
    slack d * √v ≤ M := by
  have hp : 0 < M := zero_lt_one.trans_le hm
  rw [slack, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  apply (sqrt_le_sqrt h).trans
  rw [sqrt_mul (by positivity : (0:ℝ) ≤ d), sqrt_sq hp.le, mul_comm]
  gcongr; linarith

omit [Fintype W] in
lemma profile_quantile {b : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (f : I → W → W) (z : ℝ) (he : 28 * slack (Fintype.card I) ≤ η z) :
    softF A f (position A z f - C z * width b) < Φ z ∧
    Φ z + 7*slack (Fintype.card I) < F A f (position A z f + C z * width b) := by
  have hh (i : I) (j) : logs A f i j ∈ Set.Icc 0 (width b) :=
    width_bound _ (bound i) j
  have hv : σsq E (logs A f) = √(varLog A f) ^ 2 := (sq_sqrt (varLog_nn A f)).symm
  exact quantiles (flat (∀ i, E i)) (logMass A f) (μ := meanLog A f) (width_ge hb) z
    (sqrt_nonneg (varLog A f)) he (slack_var (width_ge hb) (var_bound E _ hh))
    ((var_total E (logs A f)).trans hv) fun h =>
      finite_normal E (logs A f) h hv (width_pos hb).le hh

variable {b R r t : ℕ} (hb : 2 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))

include hb bound inj hr ht ht'
theorem below (z : ℝ) (he : 28*slack (Fintype.card I) ≤ η z)
    (h : log t ≤ Q A z - C z * width b) :
    efficiency A R t < Φ z := by
  obtain ⟨f,hf,hq⟩ := (Q_spec A z).1
  rw [← hq] at h
  exact lt_of_le_of_lt ((eff_upper A inj hr ht ht' f hf).trans
    ((flat _).soft_mono (logMass A f) h)) (profile_quantile A (by omega) bound f z he).1

theorem above (hd : 3 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    (z : ℝ) (he : 28*slack (Fintype.card I) ≤ η z)
    (reg : 2*b^2*t ≤ Fintype.card (∀ i, E i) ∨
      ∃ U : Finset I, (∀ i ∈ U, 2 ≤ homNumber (A i)) ∧
        log (2*(b:ℝ)^2) + shift b r (Fintype.card W) (Fintype.card I) ≤ Blocks.gap b * U.card)
    (h : Q A z + C z * width b + shift b r (Fintype.card W) (Fintype.card I) ≤ log t) :
    Φ z < efficiency A R t := by
  obtain ⟨_,_,f,hf,hd'⟩ := uniform_window A hb bound inj hr hd hR ht ht' reg
  have hq := (Q_spec A z).2 f hf
  have hs := (profile_quantile A (by omega) bound f z he).2
  have hh : Φ z + 7*slack (Fintype.card I) < efficiency A R t + 7*slack (Fintype.card I) :=
    hs.trans_le (((flat _).cdf_mono (logMass A f) (by linarith)).trans hd')
  linarith

end Covers.Product
