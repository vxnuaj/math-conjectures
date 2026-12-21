import Covering.Envelope
import Covering.Cuts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform transition estimates by comparing pairs of target quantiles.
The standardized log demand need not converge, or even be bounded. -/
noncomputable section
open Filter Topology Real Finset

namespace Covers.Product
open Gauss

def sd (l u x : ℝ) := if 0 ≤ x then u else l
def standardized (l u h : ℝ) := h / sd l u h

lemma sd_slope {l u x y : ℝ} (h : l ≤ u) (hxy : x ≤ y) :
    x*sd l u x + (y-x)*l ≤ y*sd l u y := by
  unfold sd
  split_ifs <;> nlinarith

lemma standardized_eq {l u : ℝ} (h : 0 < l) (h' : l ≤ u) (x : ℝ) :
    standardized l u x * sd l u (standardized l u x) = x := by
  have hu := h.trans_le h'
  by_cases hx : 0 ≤ x
  · have hq := div_nonneg hx hu.le
    simp only [standardized, sd, if_pos hx, if_pos hq, div_mul_cancel₀ _ hu.ne']
  have hq := div_neg_of_neg_of_pos (lt_of_not_ge hx) h
  simp only [standardized, sd, if_neg hx, if_neg (not_le.mpr hq), div_mul_cancel₀ _ h.ne']

def costShift (b r v d : ℕ) (c z : ℝ) :=
  c*z^2/4 + C z * width b + fullShift b r v d

def comparison (e h l u z a : ℝ) :=
    (h ≤ z*sd l u z - a → e < Φ z) ∧ (z*sd l u z + a ≤ h → Φ z < e)

lemma cost_ge {b : ℕ} (hb : 2 ≤ b) (r v d : ℕ) {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    C z * width b ≤ costShift b r v d c z := by
  have h₁ := (shift_nn ..).trans (shift_le hb r v d)
  unfold costShift
  linarith [show 0 ≤ c*z^2/4 by positivity]

lemma slack_lim : Tendsto slack atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop
  unfold slack
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp h)

lemma slack_small (z : ℝ) : ∀ᶠ d in atTop, 28*slack d ≤ η z := by
  have h : Tendsto (fun n => 28*slack n) atTop (𝓝 0) :=
    by simpa using slack_lim.const_mul 28
  exact (h.eventually (gt_mem_nhds (η_pos z))).mono fun _ hh => le_of_lt hh

lemma merge_comparison {T : Type} {L : Filter T}
    {e h l u : T → ℝ} {a : T → ℝ → ℝ}
    (he : ∀ᶠ n in L, e n ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ᶠ n in L, 0 < l n ∧ l n ≤ u n)
    (ha : ∀ z, Tendsto (fun n => a n z / l n) L (𝓝 0))
    (hh : ∀ z, ∀ᶠ n in L, comparison (e n) (h n) (l n) (u n) z (a n z)) :
    Tendsto (fun n => Φ (standardized (l n) (u n) (h n)) - e n) L (𝓝 0) := by
  let P := fun n => Φ (standardized (l n) (u n) (h n))
  have hp : ∀ᶠ n in L, P n ∈ Set.Icc (0:ℝ) 1 :=
    Eventually.of_forall fun _ => ⟨(mem _).1.le,(mem _).2.le⟩
  apply merge hp he
  · intro x y hxy
    filter_upwards [hs,hh x,(ha x).eventually (gt_mem_nhds (sub_pos.mpr hxy))]
      with n hs hh ha hP
    have hn := strict.le_iff_le.mp hP
    have h1 := sd_slope hs.2 (hxy.le.trans hn)
    rw [standardized_eq hs.1 hs.2] at h1
    apply hh.2
    linarith [(div_lt_iff₀ hs.1).mp ha,mul_le_mul_of_nonneg_right hn hs.1.le]
  intro x y hxy
  filter_upwards [hs,hh y,(ha y).eventually (gt_mem_nhds (sub_pos.mpr hxy))]
    with n hs hh ha hP
  have hn := strict.le_iff_le.mp hP
  have h1 := sd_slope hs.2 (hn.trans hxy.le)
  rw [standardized_eq hs.1 hs.2] at h1
  apply hh.1
  linarith [(div_lt_iff₀ hs.1).mp ha,mul_le_mul_of_nonneg_right hn hs.1.le]

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

def low := √(extremeVar A (-1))
def high := √(extremeVar A 1)

omit [DecidableEq I] in
lemma sd_order : low A ≤ high A := sqrt_le_sqrt (sum_le_sum fun i _ => frontVar_order (A i))

omit [DecidableEq I] in
lemma sd_eq (z : ℝ) : √(extremeVar A z) = sd (low A) (high A) z := by
  unfold sd
  split
  next h =>
    unfold high extremeVar
    congr 1
    exact sum_congr rfl fun i _ => (frontVar_sign (A i) (z := z)).trans (if_pos h)
  next h =>
    unfold low extremeVar
    congr 1
    exact sum_congr rfl fun i _ => (frontVar_sign (A i) (z := z)).trans (if_neg h)

theorem comparison_of_product {b R r t : ℕ} (hb : 2 ≤ b)
    (bound : ∀ i, Fintype.card (E i) ≤ b)
    (inj : ∀ i, Function.Injective (A i)) (hr : uniform A R)
    (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
    (hd : 3 ≤ Fintype.card I) (hR : R ≤ Fintype.card I * r)
    {c : ℝ} (hc : 0 ≤ c) (hpen : ∀ i, penalty (A i) ≤ c)
    (z : ℝ) (he : 28*slack (Fintype.card I) ≤ η z) :
    comparison (efficiency A R t) (log t - centerPoint A) (low A) (high A) z
      (costShift b r (Fintype.card W) (Fintype.card I) c z) := by
  obtain ⟨h₁,h₂⟩ := mixed_threshold A hb bound inj hr ht ht' hd hR hc hpen z he
  rw [reference, sd_eq] at h₁ h₂
  constructor
  · intro h
    apply h₁
    linarith [cost_ge hb r (Fintype.card W) (Fintype.card I) hc z]
  intro h
  apply h₂
  unfold costShift at h
  linarith
end Covers.Product
