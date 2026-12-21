import Covering.LogRate
import Covering.Uniform

/-! Cost relative to counting, compared with multiplicities seen
by a uniform original edge. No limit is taken in this comparison. -/
open Finset Real
noncomputable section
namespace Covers.Product
open Law
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (A : ∀ i, E i → Finset W)

def logMass (f : I → W → W) := totalSum (logs A f)

def F (f : I → W → W) (a : ℝ) := (flat (∀ i, E i)).cdf (logMass A f) a

def softF (f : I → W → W) (a : ℝ) := (flat (∀ i, E i)).soft (logMass A f) a

def efficiency (r t : ℕ) : ℝ := ((t : ℝ) / Fintype.card (∀ i, E i)) / delta A r t

omit [Fintype W] in
theorem soft_score (f : I → W → W) (a : ℝ) :
    softF A f a = exp a / Fintype.card (∀ i, E i) * tensor A (exp (-a)) f := by
  rw [tensor_mass]
  unfold softF soft avg Tilt.mass logMass
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  rw [div_eq_mul_inv (exp a), mul_comm (exp a), mul_assoc,
    mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add, add_neg_cancel,
    exp_zero, ← sub_eq_add_neg]
  simp [flat]

omit [Fintype W] in
theorem soft_mem (f : I → W → W) (a : ℝ) : softF A f a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(flat _).nn fun _ => le_min zero_le_one (exp_pos _).le, (flat _).le fun _ => min_le_left ..⟩

variable {r t : ℕ} (inj : ∀ i, Function.Injective (A i))
    (hr : uniform A r) (ht : 0 < t) (ht' : t ≤ Fintype.card (∀ i, E i))
include inj hr ht ht'

theorem delta_pos : 0 < delta A r t := by
  have hl := lower A inj hr ht ht'
  have hL : 0 < L A (1/t) := zero_lt_one.trans_le (size_of_large_scale A ht ht' le_rfl)
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hl) hL.le

theorem eff_upper (f : I → W → W) (hf : valid A f) :
    efficiency A r t ≤ softF A f (log t) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have h := lower A inj hr ht ht'
  rw [soft_score, exp_neg, exp_log hp, ← one_div, efficiency, div_le_iff₀ (delta_pos A inj hr ht ht'),
    mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_right ((optimizer A _).2 f hf)
    (delta_pos A inj hr ht ht').le)

theorem eff_mem : efficiency A r t ∈ Set.Ioc (0:ℝ) 1 := by
  have hδ := delta_pos A inj hr ht ht'
  exact ⟨by unfold efficiency; positivity, (eff_upper A inj hr ht ht' _ (valid_id A)).trans
    (soft_mem ..).2⟩

theorem eff_upper_cdf (f : I → W → W) (hf : valid A f) (u : ℝ) :
    efficiency A r t ≤ F A f (log t + u) + exp (-u) :=
  (eff_upper A inj hr ht ht' f hf).trans (soft_bounds _ _ _ _).2

theorem eff_lower {e k : ℝ} (hk : 1 ≤ k)
    (hu : delta A r t ≤ (1 + 7*e)*k / L A (k/t)) :
    ∃ f, valid A f ∧ softF A f (log t - log k) ≤ (1+7*e)*efficiency A r t := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  have hp' := zero_lt_one.trans_le hk
  have hδ := delta_pos A inj hr ht ht'
  have hL := zero_lt_one.trans_le (size_of_large_scale A ht ht' hk)
  refine ⟨minimizer A (k/t), (optimizer A _).1, ?_⟩
  rw [soft_score, neg_sub, exp_sub, exp_sub, exp_log hp, exp_log hp', efficiency]
  have he : delta A r t * L A (k/t) ≤ (1 + 7*e)*k := (le_div_iff₀ hL).mp hu
  have h : 0 < (Fintype.card (∀ i, E i) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← mul_div_assoc, le_div_iff₀ hδ]
  change t / k / (Fintype.card (∀ i, E i) : ℝ) * L A (k/t) * delta A r t ≤ _
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left he hp.le]

theorem eff_lower_cdf {e k : ℝ} (hk : 1 ≤ k)
    (hu : delta A r t ≤ (1 + 7*e)*k / L A (k/t)) :
    ∃ f, valid A f ∧ F A f (log t - log k) ≤ (1+7*e)*efficiency A r t := by
  obtain ⟨f,hf,h⟩ := eff_lower A inj hr ht ht' hk hu
  exact ⟨f,hf,(soft_bounds _ _ _ 0).1.trans h⟩

def window (r t : ℕ) (w ε : ℝ) :=
  efficiency A r t ∈ Set.Ioc (0:ℝ) 1 ∧
    (∀ f, valid A f → efficiency A r t ≤ F A f (log t + w) + ε) ∧
    (∃ f, valid A f ∧ F A f (log t - w) ≤ efficiency A r t + ε)

theorem window_of_estimate {e k w ε : ℝ} (he : 0 ≤ e) (hk : 1 ≤ k)
    (hu : delta A r t ≤ (1 + 7*e)*k / L A (k/t))
    (hw : log k ≤ w) (hu' : exp (-w) ≤ ε) (hl : 7*e ≤ ε) : window A r t w ε := by
  have h := eff_mem A inj hr ht ht'
  refine ⟨h,fun f hf => (eff_upper_cdf A inj hr ht ht' f hf w).trans
    (add_le_add le_rfl hu'),?_⟩
  obtain ⟨f,hf,hg⟩ := eff_lower_cdf A inj hr ht ht' hk hu
  refine ⟨f,hf,le_trans ((flat _).cdf_mono (logMass A f) (sub_le_sub_left hw _)) ?_⟩
  apply hg.trans
  nlinarith [h.2]
end Covers.Product
