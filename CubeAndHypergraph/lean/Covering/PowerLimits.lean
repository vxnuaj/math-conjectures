import Covering.Sequences

/-! Powers of a fixed hypergraph. The limiting density is taken at each
fixed d and demand, followed by a limit over the power d. -/
open Filter Topology Real Finset
noncomputable section
namespace Covers.Product
open Gauss

lemma sqrt_nat_top : Tendsto (fun d : ℕ => √(d:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma const_sqrt (a : ℝ) : Tendsto (fun d : ℕ => a / √(d:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_nat_top

lemma log_sqrt : Tendsto (fun d : ℕ => log (d + 1 : ℝ) / √(d:ℝ)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun d : ℕ => log (d:ℝ) / √(d:ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, sqrt_eq_rpow] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := h₀.add (const_sqrt (log 2))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) h ?_ ?_
  · exact Eventually.of_forall fun d =>
      div_nonneg (log_nonneg (by simp)) (sqrt_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [← add_div, ← log_mul (by linarith : (d:ℝ) ≠ 0) (by norm_num)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (sqrt_nonneg _)

lemma shift_lim (b r v : ℕ) :
    Tendsto (fun d : ℕ => fullShift b r v d / √(d:ℝ)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun d : ℕ => shift b r v d / √(d:ℝ)) atTop (𝓝 0) := by
    have h := (const_sqrt (log (D b r v))).add (log_sqrt.const_mul 3)
    rw [mul_zero, add_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun d => by unfold shift; ring
  have h := h₀.add (((const_sqrt (log (2*(b:ℝ)^2))).add h₀).const_mul
      (width b / Blocks.gap b))
  rw [add_zero, mul_zero, add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun d => by unfold fullShift; ring

lemma cost_lim (b r v : ℕ) (c z : ℝ) :
    Tendsto (fun d : ℕ => costShift b r v d c z / √(d:ℝ)) atTop (𝓝 0) := by
  have h := (const_sqrt (c*z^2/4 + C z * width b)).add (shift_lim b r v)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun _ => by unfold costShift; ring

theorem limit_by_cuts {P : ℕ → ℝ} {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hP : ∀ᶠ d in atTop, P d ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ z, p < Φ z → ∀ᶠ d in atTop, P d < Φ z)
    (hl : ∀ z, Φ z < p → ∀ᶠ d in atTop, Φ z < P d) :
    Tendsto P atTop (𝓝 p) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h|h
    · exact hP.mono fun _ hh => h.trans_le hh.1
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    obtain ⟨z,rfl⟩ := onto ⟨h.trans_lt hb,hb'.trans_le hp.2⟩
    exact (hl z hb').mono fun _ hh => hb.trans hh
  intro a ha
  rcases lt_or_ge 1 a with h|h
  · exact hP.mono fun _ hh => hh.2.trans_lt h
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨z,rfl⟩ := onto ⟨hp.1.trans_lt hb,hb'.trans_le h⟩
  exact (hu z hb).mono fun _ hh => hh.trans hb'

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
    (G : J → Finset W)

def powerEff (r : ℕ) (t : ℕ → ℕ) (d : ℕ) := efficiency (factors G d) (d*r) (t d)
def gapLog (t : ℕ → ℕ) (d : ℕ) := log (t d) - d*peak G
def drift (t : ℕ → ℕ) (d : ℕ) := gapLog G t d / √(d:ℝ)
def powerLoss (r d : ℕ) (z : ℝ) :=
  costShift (max 2 (Fintype.card J)) r (Fintype.card W) d (penalty G) z / √(d:ℝ)
def sMinus := √(frontVar G (-1))
def sPlus := √(frontVar G 1)

lemma s_order : sMinus G ≤ sPlus G := sqrt_le_sqrt (frontVar_order G)

lemma sd_power (z) : √(frontVar G z) = sd (sMinus G) (sPlus G) z := by
  by_cases hz : 0 ≤ z <;> simp [sd,sMinus,sPlus,frontVar_sign G (z:=z),hz]

lemma loss_lim (r : ℕ) (z : ℝ) :
    Tendsto (fun d => powerLoss G r d z) atTop (𝓝 0) := cost_lim _ _ _ _ _

variable (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
    (t : ℕ → ℕ) (ht : ∀ d, 0 < d → 1 ≤ t d ∧ t d ≤ Fintype.card J ^ d)
include inj rank ht

lemma power_mem : ∀ᶠ d in atTop, powerEff G r t d ∈ Set.Ioc (0:ℝ) 1 := by
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  have hs : t d ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using (ht d hd).2
  exact eff_mem (factors G d) (fun _ => inj) h (ht d hd).1 hs

lemma power_closed : ∀ᶠ d in atTop, powerEff G r t d ∈ Set.Icc (0:ℝ) 1 :=
  (power_mem G inj rank t ht).mono fun _ hh => ⟨hh.1.le,hh.2⟩

lemma ev_power (z : ℝ) : ∀ᶠ d in atTop,
    comparison (powerEff G r t d) (drift G t d) (sMinus G) (sPlus G) z (powerLoss G r d z) := by
  filter_upwards [eventually_ge_atTop 3,slack_small z] with d hd he
  have hd' : 0 < d := by omega
  have hs : 0 < √(d:ℝ) := by positivity
  have h : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  have hsize : t d ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using (ht d hd').2
  let b := max 2 (Fintype.card J)
  obtain ⟨hl,hu⟩ := mixed_threshold (factors G d) (b := b) (r := r) (le_max_left ..)
    (fun _ => le_max_right ..) (fun _ => inj) h (ht d hd').1 hsize (by simpa using hd) (by simp)
    (penalty_nn G) (fun _ => le_rfl) z (by simpa using he)
  rw [reference_power,sd_power] at hl hu
  rw [Fintype.card_fin] at hu
  have hcost := cost_ge (show 2 ≤ b from le_max_left ..) r (Fintype.card W) d (penalty_nn G) z
  unfold comparison drift gapLog powerLoss
  constructor
  · intro hh
    apply hl
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hs] at hh
    dsimp [b] at *
    linarith
  intro hh
  apply hu
  rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hs] at hh
  dsimp [b,costShift] at *
  linarith

theorem power_gaussian (hp : 0 < sMinus G) :
    Tendsto (fun d => Φ (standardized (sMinus G) (sPlus G) (drift G t d)) - powerEff G r t d)
      atTop (𝓝 0) := by
  apply merge_comparison (a := powerLoss G r) (power_closed G inj rank t ht)
    (Eventually.of_forall fun _ => ⟨hp,s_order G⟩) _ (ev_power G inj rank t ht)
  intro z
  simpa using (loss_lim G r z).div_const (sMinus G)

theorem power_sharp (hp : 0 < sPlus G) :
    Tendsto (powerEff G r t) atTop (𝓝 1) ↔ Tendsto (drift G t) atTop atTop := by
  have h := eventually_gt_eff (a := powerLoss G r) (power_closed G inj rank t ht)
    (Eventually.of_forall fun _ => hp) (fun z => by
      simpa using (loss_lim G r z).div_const (sPlus G)) (ev_power G inj rank t ht)
  apply h.trans
  constructor
  · intro hh
    have h' := hh.atTop_mul_const hp
    simpa [hp.ne'] using h'
  intro hh
  exact hh.atTop_div_const hp
