import Covering.Rate

/-! Explicit errors for the logarithm of the covering density. -/
open Finset Real
noncomputable section
namespace Covers.Product
open Tilt

lemma price_pos (b : ℕ) : 0 < price b := by unfold price; positivity

lemma loss_log (M : ℝ) (d : ℕ) :
    log (loss M d) = -(2*M) - log 8 - log (d + 1) / 2 := by
  unfold loss
  rw [log_mul (by positivity) (by positivity), log_exp, one_div, log_inv,
    log_mul (by norm_num) (by positivity), log_sqrt (by positivity)]
  ring

def extra (b : ℕ) := 2 * width b + log 8 + log (price b)

lemma scale_upper {d : ℕ} (b r v : ℕ) (hd : 1 ≤ d) :
    log (scale b r v d) ≤ log (overhead b r v) + 2 * log (d + 1) := by
  have hp := overhead_pos b r v
  have hd' : 0 < scale b r v d :=
    zero_lt_one.trans_le (scale_budget b v hd (le_refl (d*r))).1
  have h : scale b r v d ≤ overhead b r v * ((d:ℝ)+1)^2 := by
    unfold scale
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    have ht := log_le_sub_one_of_pos (show (0:ℝ) < d + 1 by positivity)
    nlinarith [(Nat.cast_nonneg (α := ℝ) d)]
  apply (log_le_log hd' h).trans
  rw [log_mul hp.ne' (by positivity), log_pow]
  norm_num

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  (A : ∀ i, E i → Finset W)

lemma log_shift {a c z : ℝ} {f : I → W → W} (hf : valid A f)
    (hz : z ∈ Set.Icc 0 1)
    (he : potential (logs A f) (a - c) z = exponent A (a - c)) :
    exponent A a + z*c ≤ exponent A (a - c) := by
  rw [← he]
  have h := (exponent_spec A a).2 f hf z hz
  unfold potential at *
  linarith

variable {b t r R : ℕ} (hb : 1 ≤ b) (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (hd : 1 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))

include hb bound inj hr hd hR ht ht'
/-- The exponent of the multiplier can be reduced by a minimizing tilt at the shifted cap. -/
theorem tilted_error :
    let d := Fintype.card I
    let k := scale b r (Fintype.card W) d
    let err := log (delta A R t) + exponent A (log t)
    0 ≤ err ∧ ∀ f, valid A f → ∀ z ∈ Set.Icc 0 1,
      potential (logs A f) (log t - log k) z = exponent A (log t - log k) →
      err ≤ extra b + log (d + 1) / 2 + (1-z) * log k := by
  intro d k err
  have hp : (0 : ℝ) < t := by positivity
  have hk : 0 < k := zero_lt_one.trans_le (scale_budget b (Fintype.card W) hd hR).1
  obtain ⟨lo, up, _⟩ := all_demands A hb bound inj hr hd hR ht ht'
  have hL : 0 < L A (1/t) := zero_lt_one.trans_le (size_of_large_scale A ht ht' le_rfl)
  have hδ := (one_div_pos.mpr hL).trans_le lo
  have he := exp_upper A (log t)
  rw [exp_neg, exp_log hp, ← one_div] at he
  constructor
  · have h := log_le_log (one_div_pos.mpr hL) lo
    have h' := log_le_log hL he
    rw [one_div, log_inv] at h
    rw [log_exp] at h'
    unfold err
    linarith
  intro f hf z hz heq
  have hs := log_shift A hf hz heq
  have hl := (exp_bounds A hb bound (log t - log k)).1
  rw [neg_sub, exp_sub, exp_log hk, exp_log hp] at hl
  have hc : 0 < price b := price_pos b
  have hw : 0 < loss (width b) d := loss_pos .. 
  have ha : 0 < loss (width b) d * exp (exponent A (log t - log k)) :=
    mul_pos hw (exp_pos _)
  have hlog := log_le_log ha hl
  have hu := log_le_log hδ up
  change log (delta A R t) ≤ log (price b * k / L A (k/t)) at hu
  rw [log_div (mul_pos hc hk).ne' (ha.trans_le hl).ne', log_mul hc.ne' hk.ne'] at hu
  rw [log_mul hw.ne' (exp_pos _).ne', loss_log, log_exp] at hlog
  unfold err extra
  dsimp [d] at *
  linarith

theorem log_error :
    let d := Fintype.card I
    log (delta A R t) + exponent A (log t) ∈
      Set.Icc 0 (extra b + log (overhead b r (Fintype.card W)) + 5 / 2 * log (d + 1)) := by
  intro d
  let k := scale b r (Fintype.card W) d
  obtain ⟨lo, hu⟩ := tilted_error A hb bound inj hr hd hR ht ht'
  obtain ⟨f, hf, z, hz, he⟩ := (exponent_spec A (log t - log k)).1
  have h := hu f hf z hz he
  have hn : 0 ≤ log k := log_nonneg (scale_budget b (Fintype.card W) hd hR).1
  have hs := scale_upper b r (Fintype.card W) hd
  have he' := mul_nonneg hz.1 hn
  refine ⟨lo, ?_⟩
  dsimp [k, d] at *
  linarith

omit hb bound inj hr hd hR ht ht' in
theorem power_rate {J : Type} [Fintype J] [Nonempty J] (G : J → Finset W)
    (hinj : Function.Injective G) {r d t : ℕ} (hu : ∀ j, (G j).card = r)
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hs : t ≤ Fintype.card J ^ d) :
    let b := Fintype.card J
    let A := factors G d
    let τ := log t / d
    (loss (width b) d * exp (d * rate G τ) ≤ L A (1/t) ∧ L A (1/t) ≤ exp (d * rate G τ)) ∧
    log (delta A (d*r) t) + d * rate G τ ∈
      Set.Icc 0 (extra b + log (overhead b r (Fintype.card W)) + 5 / 2 * log (d+1)) := by
  intro b A τ
  have hu' : uniform A (d*r) := by
    simpa using uniform_sum A (fun _ => r) (fun _ j => hu j)
  have hs' : t ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using hs
  have he : d * τ = log t := by
    have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
    unfold τ; field_simp
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
  refine ⟨?_, ?_⟩
  · have h := rate_bounds G d τ
    rwa [he, exp_neg, exp_log ht', ← one_div] at h
  have h := log_error A (b := b) (r := r) (show 1 ≤ b from Fintype.card_pos)
    (fun _ => le_rfl) (fun _ => hinj) hu' (by simpa using hd) (by simp) ht hs'
  have he' := exponent_power G d τ
  rw [he] at he'
  simpa only [A, Fintype.card_fin, he'] using h
end Covers.Product
