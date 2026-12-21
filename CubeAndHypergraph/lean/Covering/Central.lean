import Covering.PowerLimits

/-! Limiting multiplier relative to counting. We keep the demand sequence
arbitrary and make explicit the direction of each limiting implication. -/
open Filter Topology Real
noncomputable section
namespace Covers.Product
open Gauss

lemma slope_strict {l u x y : ℝ} (hl : 0 < l) (hu : l ≤ u) (h : x < y) :
    x*sd l u x < y*sd l u y :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h) hl)) (sd_slope hu h.le)

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
  (G : J → Finset W)
def relative (r : ℕ) (t : ℕ → ℕ) (d : ℕ) :=
  delta (factors G d) (d*r) (t d) / ((t d:ℝ) / (Fintype.card J:ℝ)^d)

omit [Fintype W] [Nonempty J] in
lemma relative_eq (r : ℕ) (t : ℕ → ℕ) : relative G r t = fun d => (powerEff G r t d)⁻¹ := by
  funext d
  unfold relative powerEff efficiency
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_div]

omit [Fintype W] [Nonempty J] in
lemma flip {r : ℕ} {t : ℕ → ℕ} {p : ℝ} (hp : p ≠ 0) :
    Tendsto (powerEff G r t) atTop (𝓝 p) ↔ Tendsto (relative G r t) atTop (𝓝 p⁻¹) := by
  rw [relative_eq]
  constructor
  · exact fun h => h.inv₀ hp
  intro h
  simpa using h.inv₀ (inv_ne_zero hp)

variable (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
    (t : ℕ → ℕ) (ht : ∀ d, 0 < d → 1 ≤ t d ∧ t d ≤ Fintype.card J ^ d)
include inj rank ht

theorem flip_zero :
    Tendsto (powerEff G r t) atTop (𝓝 0) ↔ Tendsto (relative G r t) atTop atTop := by
  rw [relative_eq]
  constructor
  · intro h
    have h' : Tendsto (powerEff G r t) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
        ((power_mem G inj rank t ht).mono fun _ hh => hh.1)
    exact h'.inv_tendsto_nhdsGT_zero
  intro h
  change Tendsto (powerEff G r t)⁻¹ atTop atTop at h
  simpa using h.inv_tendsto_atTop

lemma single_limit {p x : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hx : Tendsto (drift G t) atTop (𝓝 x))
    (hu : ∀ z, p < Φ z → x < z * sd (sMinus G) (sPlus G) z)
    (hl : ∀ z, Φ z < p → z * sd (sMinus G) (sPlus G) z < x) :
    Tendsto (powerEff G r t) atTop (𝓝 p) := by
  apply limit_by_cuts hp (power_closed G inj rank t ht)
  · intro z hz
    have hh := hx.add (loss_lim G r z)
    rw [add_zero] at hh
    filter_upwards [ev_power G inj rank t ht z, hh.eventually (gt_mem_nhds (hu z hz))]
      with d h₁ h₂
    exact h₁.1 (le_sub_iff_add_le.mpr (le_of_lt h₂))
  intro z hz
  have hh := hx.sub (loss_lim G r z)
  rw [sub_zero] at hh
  filter_upwards [ev_power G inj rank t ht z, hh.eventually (lt_mem_nhds (hl z hz))]
    with d h₁ h₂
  exact h₁.2 (le_sub_iff_add_le.mp (le_of_lt h₂))

theorem gaussian_ratio (hp : 0 < sMinus G) {x : ℝ} (hx : Tendsto (drift G t) atTop (𝓝 x)) :
    Tendsto (relative G r t) atTop (𝓝 ((Φ (standardized (sMinus G) (sPlus G) x))⁻¹)) := by
  let q := standardized (sMinus G) (sPlus G) x
  have he : q * sd (sMinus G) (sPlus G) q = x := standardized_eq hp (s_order G) x
  apply (flip G (mem q).1.ne').mp
  apply single_limit G inj rank t ht ⟨(mem q).1.le,(mem q).2.le⟩ hx
  · exact fun _ h => he ▸ slope_strict hp (s_order G) (strict.lt_iff_lt.mp h)
  exact fun _ h => (slope_strict hp (s_order G) (strict.lt_iff_lt.mp h)).trans_eq he

theorem central (hp : 0 < sMinus G) (hx : Tendsto (drift G t) atTop (𝓝 0)) :
    Tendsto (relative G r t) atTop (𝓝 2) := by
  simpa [standardized,half] using gaussian_ratio G inj rank t ht hp hx

theorem counting_iff (hp : 0 < sPlus G) :
    Tendsto (relative G r t) atTop (𝓝 1) ↔ Tendsto (drift G t) atTop atTop := by
  simpa only [inv_one] using
    (flip G (r := r) (t := t) (p := 1) one_ne_zero).symm.trans (power_sharp G inj rank t ht hp)

theorem upper_tail (hx : Tendsto (drift G t) atTop atTop) :
    Tendsto (relative G r t) atTop (𝓝 1) := by
  suffices h : Tendsto (powerEff G r t) atTop (𝓝 1) from by
    simpa using (flip G one_ne_zero).mp h
  apply limit_by_cuts ⟨zero_le_one,le_rfl⟩ (power_closed G inj rank t ht)
  · exact fun z h => ((mem z).2.not_ge h.le).elim
  intro z _
  let a := z * sd (sMinus G) (sPlus G) z
  filter_upwards [ev_power G inj rank t ht z, hx.eventually (eventually_ge_atTop (a+1)),
    (loss_lim G r z).eventually (gt_mem_nhds zero_lt_one)] with d h hx he
  exact h.2 (le_trans (add_le_add le_rfl (le_of_lt he)) hx)

theorem lower_tail (hx : Tendsto (drift G t) atTop atBot) :
    Tendsto (relative G r t) atTop atTop := by
  apply (flip_zero G inj rank t ht).mp
  apply limit_by_cuts ⟨le_rfl,zero_le_one⟩ (power_closed G inj rank t ht)
  · intro z _
    let a := z * sd (sMinus G) (sPlus G) z
    filter_upwards [ev_power G inj rank t ht z, hx.eventually (eventually_le_atBot (a-1)),
      (loss_lim G r z).eventually (gt_mem_nhds zero_lt_one)] with d h hx he
    exact h.1 (le_trans hx (sub_le_sub_left (le_of_lt he) _))
  exact fun z h => ((mem z).1.not_ge h.le).elim

theorem divergence_iff (hp : 0 < sMinus G) :
    Tendsto (relative G r t) atTop atTop ↔ Tendsto (drift G t) atTop atBot := by
  rw [← flip_zero G inj rank t ht]
  have h := eventually_lt_eff (a := powerLoss G r) (power_closed G inj rank t ht)
    (Eventually.of_forall fun _ => hp) (fun z => by
      simpa using (loss_lim G r z).div_const (sMinus G)) (ev_power G inj rank t ht)
  apply h.trans
  constructor
  · intro hh
    simpa [hp.ne'] using hh.atBot_mul_const hp
  exact fun h => h.atBot_div_const hp

end Covers.Product
