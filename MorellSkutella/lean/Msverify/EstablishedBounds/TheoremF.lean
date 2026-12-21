/-
# TheoremF.lean — corrected Theorem F and its conditional corollary

This file gives pointwise results over a linearly ordered field.
TheoremFGraph.lean derives the inputs from actual graph choices,
TheoremFExistence.lean constructs ordinary leaves, and
TheoremFControls.lean realizes the failed assertions on graphs.

The `LeafArcData` fields isolate the scalar hypotheses needed at one arc.
No damage conclusion is included among those fields.  The two structural
fields concerning `n` say that a chosen P₁ uses a positive-support arc and
that a full-value arc is forced onto P₁.

The original repository text contained four incorrect pieces of arithmetic:

* `w + ℓ ≤ ρ₂ - ρ₁` without assuming both raw windows are positive;
* the resulting lower bound on the level-1 interval width;
* the gloss that a forced direction always chooses the metrically nearest
  grid point;
* a claimed `e₂ - e₃` bound on gaps between joint offsets.

The repaired proof uses `w + ℓ ≤ ρ₂ < e₃`.  At level 2 it uses the two
adjacent e₂-grid offsets, whose gap is e₂.
-/
import Mathlib

namespace Msverify.EstablishedBounds.TheoremF

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Indicator of membership in a selected path. -/
def indicator (b : Bool) : 𝕜 := if b then 1 else 0

/-- Upper residual-damage window. -/
def upperWindow (ρ1 ρ2 p1 p2 : 𝕜) : 𝕜 :=
  max (ρ2 * (1 - p2) - ρ1 * p1) 0

/-- Lower residual-damage window. -/
def lowerWindow (ρ1 ρ2 p1 p2 : 𝕜) : 𝕜 :=
  max (ρ2 * p2 - ρ1 * (1 - p1)) 0

/-- Scalar data and invariants at one arc of a valid peel-and-round leaf. -/
structure LeafArcData (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] where
  e1 : 𝕜
  e2 : 𝕜
  e3 : 𝕜
  ρ1 : 𝕜
  ρ2 : 𝕜
  p1 : 𝕜
  p2 : 𝕜
  f : 𝕜
  α : 𝕜
  β : 𝕜
  σ : 𝕜
  h : 𝕜
  q : ℕ
  n : ℕ
  onP1 : Bool
  onP2 : Bool
  e3_pos : 0 < e3
  e3_le_e2 : e3 ≤ e2
  e1_eq : e1 = (q : 𝕜) * e2
  q_pos : 1 ≤ q
  h_eq : h = (n : 𝕜) * e2
  n_le_q : n ≤ q
  onP1_support : onP1 = true → 1 ≤ n
  full_forced : n = q → onP1 = true
  ρ1_nonneg : 0 ≤ ρ1
  ρ2_nonneg : 0 ≤ ρ2
  ρ2_lt_e3 : ρ2 < e3
  demand_order : e2 + ρ2 ≤ e1 + ρ1
  p1_nonneg : 0 ≤ p1
  p1_le_one : p1 ≤ 1
  p2_nonneg : 0 ≤ p2
  p2_le_one : p2 ≤ 1
  f_nonneg : 0 ≤ f
  f_lt_e3 : f < e3
  alpha_choice : α = -f ∨ (0 < f ∧ α = e3 - f)
  beta_lower : -(e2 - e3) ≤ β
  beta_upper : β ≤ e2 - e3
  sigma_eq : σ = α + β

namespace LeafArcData

variable (L : LeafArcData 𝕜)

def w : 𝕜 := upperWindow L.ρ1 L.ρ2 L.p1 L.p2

def ell : 𝕜 := lowerWindow L.ρ1 L.ρ2 L.p1 L.p2

def d1 : 𝕜 := L.e1 + L.ρ1

/-- Divisible-demand deviation `y' - x'`. -/
def divisibleDeviation : 𝕜 :=
  L.σ + indicator L.onP1 * L.e1 - L.h

/-- Original-demand deviation `y - x`. -/
def trueDeviation : 𝕜 :=
  L.divisibleDeviation
    + L.ρ1 * (indicator L.onP1 - L.p1)
    + L.ρ2 * (indicator L.onP2 - L.p2)

def Good : Prop := -L.d1 ≤ L.trueDeviation ∧ L.trueDeviation ≤ L.d1

theorem e2_pos : 0 < L.e2 :=
  lt_of_lt_of_le L.e3_pos L.e3_le_e2

theorem e2_le_e1 : L.e2 ≤ L.e1 := by
  have hq : (1 : 𝕜) ≤ (L.q : 𝕜) := by exact_mod_cast L.q_pos
  rw [L.e1_eq]
  nlinarith [L.e2_pos]

theorem h_nonneg : 0 ≤ L.h := by
  have hn : (0 : 𝕜) ≤ (L.n : 𝕜) := by positivity
  rw [L.h_eq]
  exact mul_nonneg hn (le_of_lt L.e2_pos)

theorem h_le_e1 : L.h ≤ L.e1 := by
  have hnq : (L.n : 𝕜) ≤ (L.q : 𝕜) := by exact_mod_cast L.n_le_q
  rw [L.h_eq, L.e1_eq]
  exact mul_le_mul_of_nonneg_right hnq (le_of_lt L.e2_pos)

theorem h_ge_e2_of_onP1 (hP1 : L.onP1 = true) : L.e2 ≤ L.h := by
  have hn : 1 ≤ L.n := L.onP1_support hP1
  have hn' : (1 : 𝕜) ≤ (L.n : 𝕜) := by exact_mod_cast hn
  rw [L.h_eq]
  nlinarith [L.e2_pos]

theorem h_le_e1_sub_e2_of_offP1 (hP1 : L.onP1 = false) :
    L.h ≤ L.e1 - L.e2 := by
  have hn_ne : L.n ≠ L.q := by
    intro hnq
    have := L.full_forced hnq
    simp [hP1] at this
  have hn_succ : L.n + 1 ≤ L.q :=
    Nat.lt_iff_add_one_le.mp (Nat.lt_of_le_of_ne L.n_le_q hn_ne)
  have hn_succ' : ((L.n + 1 : ℕ) : 𝕜) ≤ (L.q : 𝕜) := by
    exact_mod_cast hn_succ
  rw [L.h_eq, L.e1_eq]
  push_cast at hn_succ'
  nlinarith [L.e2_pos]

theorem alpha_lower : -L.e3 < L.α := by
  rcases L.alpha_choice with h | ⟨hf, h⟩
  · rw [h]
    linarith [L.f_lt_e3]
  · rw [h]
    linarith [L.e3_pos, L.f_lt_e3]

theorem alpha_upper : L.α < L.e3 := by
  rcases L.alpha_choice with h | ⟨hf, h⟩
  · rw [h]
    linarith [L.f_nonneg, L.e3_pos]
  · rw [h]
    linarith

theorem sigma_lower : -L.e2 < L.σ := by
  rw [L.sigma_eq]
  nlinarith [L.alpha_lower, L.beta_lower]

theorem sigma_upper : L.σ < L.e2 := by
  rw [L.sigma_eq]
  nlinarith [L.alpha_upper, L.beta_upper]

theorem w_nonneg : 0 ≤ L.w := by
  exact le_max_right _ _

theorem ell_nonneg : 0 ≤ L.ell := by
  exact le_max_right _ _

theorem w_le : L.w ≤ L.ρ2 * (1 - L.p2) := by
  unfold w upperWindow
  apply max_le
  · nlinarith [mul_nonneg L.ρ1_nonneg L.p1_nonneg]
  · exact mul_nonneg L.ρ2_nonneg (by linarith [L.p2_le_one])

theorem ell_le : L.ell ≤ L.ρ2 * L.p2 := by
  unfold ell lowerWindow
  apply max_le
  · nlinarith [mul_nonneg L.ρ1_nonneg
      (by linarith [L.p1_le_one] : 0 ≤ 1 - L.p1)]
  · exact mul_nonneg L.ρ2_nonneg L.p2_nonneg

/-- The corrected window bound.  The stronger bound by `ρ₂ - ρ₁` is false. -/
theorem windows_sum_le_rho2 : L.w + L.ell ≤ L.ρ2 := by
  nlinarith [L.w_le, L.ell_le]

theorem windows_sum_lt_e3 : L.w + L.ell < L.e3 :=
  lt_of_le_of_lt L.windows_sum_le_rho2 L.ρ2_lt_e3

theorem w_lt_e3 : L.w < L.e3 := by
  nlinarith [L.windows_sum_lt_e3, L.ell_nonneg]

theorem ell_lt_e3 : L.ell < L.e3 := by
  nlinarith [L.windows_sum_lt_e3, L.w_nonneg]

private theorem residual_products :
    0 ≤ L.ρ1 * L.p1 ∧
    0 ≤ L.ρ1 * (1 - L.p1) ∧
    0 ≤ L.ρ2 * L.p2 ∧
    0 ≤ L.ρ2 * (1 - L.p2) ∧
    L.ρ1 * L.p1 ≤ L.ρ1 ∧
    L.ρ1 * (1 - L.p1) ≤ L.ρ1 ∧
    L.ρ2 * L.p2 ≤ L.ρ2 ∧
    L.ρ2 * (1 - L.p2) ≤ L.ρ2 := by
  constructor
  · exact mul_nonneg L.ρ1_nonneg L.p1_nonneg
  constructor
  · exact mul_nonneg L.ρ1_nonneg (by linarith [L.p1_le_one])
  constructor
  · exact mul_nonneg L.ρ2_nonneg L.p2_nonneg
  constructor
  · exact mul_nonneg L.ρ2_nonneg (by linarith [L.p2_le_one])
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left L.p1_le_one L.ρ1_nonneg]
  constructor
  · have h := mul_le_mul_of_nonneg_left L.p1_nonneg L.ρ1_nonneg
    nlinarith [h]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left L.p2_le_one L.ρ2_nonneg]
  · have h := mul_le_mul_of_nonneg_left L.p2_nonneg L.ρ2_nonneg
    nlinarith [h]

/-- Corrected Theorem F(1): every upper-damaged arc obeys all five
necessary conditions. -/
theorem upper_damage_necessity (hdamage : L.d1 < L.trueDeviation) :
    L.onP1 = true ∧
    L.onP2 = true ∧
    0 < L.w ∧
    L.e2 - L.w < L.σ ∧
    L.e3 - L.w < L.α := by
  obtain ⟨hρ1p1, hρ1one, hρ2p2, hρ2one, hρ1p1_le, hρ1one_le,
    hρ2p2_le, hρ2one_le⟩ := L.residual_products
  have hP1 : L.onP1 = true := by
    by_contra h
    have hP1f : L.onP1 = false := Bool.eq_false_of_not_eq_true h
    cases hP2 : L.onP2 with
    | false =>
        simp [d1, trueDeviation, divisibleDeviation, indicator, hP1f, hP2] at hdamage
        nlinarith [L.sigma_upper, L.h_nonneg, L.e2_le_e1]
    | true =>
        simp [d1, trueDeviation, divisibleDeviation, indicator, hP1f, hP2] at hdamage
        nlinarith [L.sigma_upper, L.h_nonneg, L.demand_order]
  have hP2 : L.onP2 = true := by
    by_contra h
    have hP2f : L.onP2 = false := Bool.eq_false_of_not_eq_true h
    have hh := L.h_ge_e2_of_onP1 hP1
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2f] at hdamage
    nlinarith [L.sigma_upper]
  have hh := L.h_ge_e2_of_onP1 hP1
  have hraw : 0 < L.ρ2 * (1 - L.p2) - L.ρ1 * L.p1 := by
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2] at hdamage
    nlinarith [L.sigma_upper]
  have hw :
      L.w = L.ρ2 * (1 - L.p2) - L.ρ1 * L.p1 := by
    unfold w upperWindow
    exact max_eq_left (le_of_lt hraw)
  have hσ : L.e2 - L.w < L.σ := by
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2] at hdamage
    rw [hw]
    nlinarith
  have hα : L.e3 - L.w < L.α := by
    rw [L.sigma_eq] at hσ
    nlinarith [L.beta_upper]
  exact ⟨hP1, hP2, by simpa [hw] using hraw, hσ, hα⟩

/-- Corrected Theorem F(2).  The tree invariants in fact show the stronger
conclusion that a lower-damaged arc lies on neither P₁ nor P₂. -/
theorem lower_damage_necessity (hdamage : L.trueDeviation < -L.d1) :
    L.onP1 = false ∧
    L.onP2 = false ∧
    0 < L.ell ∧
    L.σ < L.ell - L.e2 ∧
    L.α < L.ell - L.e3 := by
  obtain ⟨hρ1p1, hρ1one, hρ2p2, hρ2one, hρ1p1_le, hρ1one_le,
    hρ2p2_le, hρ2one_le⟩ := L.residual_products
  have hP2 : L.onP2 = false := by
    by_contra h
    have hP2t : L.onP2 = true := Bool.eq_true_of_not_eq_false h
    cases hP1 : L.onP1 with
    | false =>
        have hh := L.h_le_e1_sub_e2_of_offP1 hP1
        simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2t] at hdamage
        nlinarith [L.sigma_lower]
    | true =>
        simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2t] at hdamage
        nlinarith [L.sigma_lower, L.h_le_e1, L.e2_le_e1]
  have hP1 : L.onP1 = false := by
    by_contra h
    have hP1t : L.onP1 = true := Bool.eq_true_of_not_eq_false h
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1t, hP2] at hdamage
    nlinarith [L.sigma_lower, L.h_le_e1, L.demand_order]
  have hh := L.h_le_e1_sub_e2_of_offP1 hP1
  have hDlower : -L.e1 < L.σ - L.h := by
    nlinarith [L.sigma_lower]
  have hraw : 0 < L.ρ2 * L.p2 - L.ρ1 * (1 - L.p1) := by
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2] at hdamage
    nlinarith
  have hell :
      L.ell = L.ρ2 * L.p2 - L.ρ1 * (1 - L.p1) := by
    unfold ell lowerWindow
    exact max_eq_left (le_of_lt hraw)
  have hσ : L.σ < L.ell - L.e2 := by
    simp [d1, trueDeviation, divisibleDeviation, indicator, hP1, hP2] at hdamage
    rw [hell]
    nlinarith
  have hα : L.α < L.ell - L.e3 := by
    rw [L.sigma_eq] at hσ
    nlinarith [L.beta_lower]
  exact ⟨hP1, hP2, by simpa [hell] using hraw, hσ, hα⟩

/-- The corrected level-1 interval has width strictly greater than e₃. -/
theorem levelOne_width :
    L.e3 < (L.e3 - L.w) - (L.ell - L.e3) := by
  nlinarith [L.windows_sum_lt_e3]

def LevelOneSafe (a : 𝕜) : Prop :=
  L.ell - L.e3 ≤ a ∧ a ≤ L.e3 - L.w

theorem down_safe_iff : L.LevelOneSafe (-L.f) ↔ L.f ≤ L.e3 - L.ell := by
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor
    · linarith
    · nlinarith [L.f_nonneg, L.w_lt_e3]

theorem up_safe_iff : L.LevelOneSafe (L.e3 - L.f) ↔ L.w ≤ L.f := by
  constructor
  · intro h
    linarith [h.2]
  · intro h
    constructor
    · nlinarith [L.f_lt_e3, L.ell_lt_e3]
    · linarith

/-- At least one local e₃-grid direction is safe.  When `f = 0`, the
actual box has the singleton offset `0`; the first disjunct supplies it. -/
theorem levelOne_local_choice :
    L.LevelOneSafe (-L.f) ∨ L.LevelOneSafe (L.e3 - L.f) := by
  by_cases h : L.f ≤ L.e3 - L.ell
  · exact Or.inl (L.down_safe_iff.mpr h)
  · apply Or.inr
    apply L.up_safe_iff.mpr
    have : L.e3 - L.ell < L.f := lt_of_not_ge h
    nlinarith [L.windows_sum_lt_e3]

theorem forced_down (h : L.f < L.w) :
    L.LevelOneSafe (-L.f) ∧ ¬L.LevelOneSafe (L.e3 - L.f) := by
  constructor
  · apply L.down_safe_iff.mpr
    nlinarith [L.windows_sum_lt_e3]
  · rw [L.up_safe_iff]
    exact not_le_of_gt h

theorem forced_up (h : L.e3 - L.ell < L.f) :
    ¬L.LevelOneSafe (-L.f) ∧ L.LevelOneSafe (L.e3 - L.f) := by
  constructor
  · rw [L.down_safe_iff]
    exact not_le_of_gt h
  · apply L.up_safe_iff.mpr
    nlinarith [L.windows_sum_lt_e3]

/-- The corrected level-2 interval has width greater than e₂ (indeed,
greater than `2*e₂-e₃`). -/
theorem levelTwo_width :
    2 * L.e2 - L.e3 <
      (L.e2 - L.w) - (L.ell - L.e2) := by
  nlinarith [L.windows_sum_lt_e3]

def LevelTwoSafe (s : 𝕜) : Prop :=
  L.ell - L.e2 ≤ s ∧ s ≤ L.e2 - L.w

/-- Any *abstract* pair of adjacent e₂-grid offsets contains a safe choice.
This arithmetic fact does not assert that both offsets are compatible with
a fixed P₃ peel at a nonnegativity boundary. -/
theorem levelTwo_adjacent_choice {r : 𝕜} (hr0 : 0 ≤ r) (hr2 : r < L.e2) :
    L.LevelTwoSafe (-r) ∨ L.LevelTwoSafe (L.e2 - r) := by
  by_cases h : L.ell - L.e2 ≤ -r
  · left
    constructor
    · exact h
    · nlinarith [hr0, L.w_lt_e3, L.e3_le_e2]
  · right
    have hr : L.e2 - L.ell < r := by linarith
    constructor
    · nlinarith [hr2, L.ell_lt_e3, L.e3_le_e2]
    · nlinarith [hr, L.windows_sum_lt_e3, L.e3_le_e2]

/-- Level-1 safety rules out both kinds of damage. -/
theorem good_of_levelOne_safe (hsafe : L.LevelOneSafe L.α) : L.Good := by
  constructor
  · by_contra h
    have hd : L.trueDeviation < -L.d1 := lt_of_not_ge h
    have hn := L.lower_damage_necessity hd
    linarith [hsafe.1, hn.2.2.2.2]
  · by_contra h
    have hd : L.d1 < L.trueDeviation := lt_of_not_ge h
    have hn := L.upper_damage_necessity hd
    linarith [hsafe.2, hn.2.2.2.2]

/-- Level-2 safety rules out both kinds of damage. -/
theorem good_of_levelTwo_safe (hsafe : L.LevelTwoSafe L.σ) : L.Good := by
  constructor
  · by_contra h
    have hd : L.trueDeviation < -L.d1 := lt_of_not_ge h
    have hn := L.lower_damage_necessity hd
    linarith [hsafe.1, hn.2.2.2.1]
  · by_contra h
    have hd : L.d1 < L.trueDeviation := lt_of_not_ge h
    have hn := L.upper_damage_necessity hd
    linarith [hsafe.2, hn.2.2.2.1]

/-- Exact mixed constrained-rounding condition: the upper window is needed
only on an arc selected by both P₁ and P₂, while the lower window is needed
only off P₂. -/
def CoupledSafe : Prop :=
  (L.onP1 = true → L.onP2 = true → L.σ ≤ L.e2 - L.w) ∧
  (L.onP2 = false → L.ell - L.e2 ≤ L.σ)

theorem good_of_coupled_safe (hsafe : L.CoupledSafe) : L.Good := by
  constructor
  · by_contra h
    have hd : L.trueDeviation < -L.d1 := lt_of_not_ge h
    have hn := L.lower_damage_necessity hd
    exact (not_lt_of_ge (hsafe.2 hn.2.1)) hn.2.2.2.1
  · by_contra h
    have hd : L.d1 < L.trueDeviation := lt_of_not_ge h
    have hn := L.upper_damage_necessity hd
    exact (not_lt_of_ge (hsafe.1 hn.1 hn.2.1)) hn.2.2.2.1

/-- The original sum identity does hold when both raw terms are nonnegative. -/
theorem windows_sum_of_nonneg
    (hu : 0 ≤ L.ρ2 * (1 - L.p2) - L.ρ1 * L.p1)
    (hv : 0 ≤ L.ρ2 * L.p2 - L.ρ1 * (1 - L.p1)) :
    L.w + L.ell = L.ρ2 - L.ρ1 := by
  unfold w ell upperWindow lowerWindow
  rw [max_eq_left hu, max_eq_left hv]
  ring

/-- At f = 0 the up option is absent. The local choice is still valid
when this restriction is imposed. -/
theorem available_first_choice :
    L.LevelOneSafe (-L.f) ∨
      (0 < L.f ∧ L.LevelOneSafe (L.e3 - L.f)) := by
  rcases L.f_nonneg.eq_or_lt with h | h
  · left
    apply L.down_safe_iff.mpr
    linarith [L.ell_lt_e3]
  · exact L.levelOne_local_choice.imp_right fun hs => ⟨h, hs⟩

/-- Sharpen F′ by using the integer number of remaining e₂-units. -/
theorem upper_damage_iff :
    L.d1 < L.trueDeviation ↔
      L.onP1 = true ∧ L.onP2 = true ∧ L.n = 1 ∧ L.e2 - L.w < L.σ := by
  constructor
  · intro hd
    obtain ⟨hp, hr, _, hs, _⟩ := L.upper_damage_necessity hd
    refine ⟨hp, hr, ?_, hs⟩
    have hmin := L.onP1_support hp
    by_contra hn
    have hn' : 2 ≤ L.n := by omega
    have hn'' : (2 : 𝕜) ≤ (L.n : 𝕜) := by exact_mod_cast hn'
    have hh : 2 * L.e2 ≤ L.h := by
      rw [L.h_eq]
      exact mul_le_mul_of_nonneg_right hn'' L.e2_pos.le
    have raw : L.ρ2 * (1 - L.p2) - L.ρ1 * L.p1 ≤ L.w := le_max_left _ _
    simp [d1, trueDeviation, divisibleDeviation, indicator, hp, hr] at hd
    nlinarith [L.w_lt_e3, L.e3_le_e2, L.sigma_upper]
  · rintro ⟨hp, hr, hn, hs⟩
    have hpw : 0 < L.w := by linarith [L.sigma_upper]
    have raw : L.w = L.ρ2 * (1 - L.p2) - L.ρ1 * L.p1 := by
      unfold w upperWindow at hpw ⊢
      exact max_eq_left (le_of_lt ((lt_max_iff.mp hpw).resolve_right (lt_irrefl _)))
    simp [d1, trueDeviation, divisibleDeviation, indicator, hp, hr, L.h_eq, hn]
    nlinarith

/-- At the lower endpoint the only dangerous unused count is q−1. -/
theorem lower_damage_iff :
    L.trueDeviation < -L.d1 ↔
      L.onP1 = false ∧ L.onP2 = false ∧ L.n + 1 = L.q ∧ L.σ < L.ell - L.e2 := by
  constructor
  · intro hd
    obtain ⟨hp, hr, _, hs, _⟩ := L.lower_damage_necessity hd
    refine ⟨hp, hr, ?_, hs⟩
    have hne : L.n ≠ L.q := by
      intro h
      have hfull := L.full_forced h
      simp [hp] at hfull
    have hq := L.n_le_q
    by_contra hn
    have hn' : L.n + 2 ≤ L.q := by omega
    have hn'' : (L.n : 𝕜) + 2 ≤ (L.q : 𝕜) := by exact_mod_cast hn'
    have hh := mul_le_mul_of_nonneg_right hn'' L.e2_pos.le
    have raw : L.ρ2 * L.p2 - L.ρ1 * (1 - L.p1) ≤ L.ell := le_max_left _ _
    simp [d1, trueDeviation, divisibleDeviation, indicator, hp, hr] at hd
    nlinarith [L.ell_lt_e3, L.e3_le_e2, L.sigma_lower, L.e1_eq, L.h_eq]
  · rintro ⟨hp, hr, hn, hs⟩
    have he : 0 < L.ell := by linarith [L.sigma_lower]
    have raw : L.ell = L.ρ2 * L.p2 - L.ρ1 * (1 - L.p1) := by
      unfold ell lowerWindow at he ⊢
      exact max_eq_left (le_of_lt ((lt_max_iff.mp he).resolve_right (lt_irrefl _)))
    simp [d1, trueDeviation, divisibleDeviation, indicator, hp, hr, L.h_eq, L.e1_eq, ← hn]
    nlinarith

/-- Exact test for a fixed valid leaf. -/
theorem good_iff :
    L.Good ↔
      (L.onP1 = true → L.onP2 = true → L.n = 1 → L.σ ≤ L.e2 - L.w) ∧
      (L.onP1 = false → L.onP2 = false → L.n + 1 = L.q → L.ell - L.e2 ≤ L.σ) := by
  unfold Good
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨fun hp hr hn => le_of_not_gt fun hs =>
      (not_lt.mpr hu) (L.upper_damage_iff.mpr ⟨hp, hr, hn, hs⟩),
      fun hp hr hn => le_of_not_gt fun hs =>
      (not_lt.mpr hl) (L.lower_damage_iff.mpr ⟨hp, hr, hn, hs⟩)⟩
  · rintro ⟨hu, hl⟩
    constructor
    · apply le_of_not_gt
      intro hd
      obtain ⟨hp, hr, hn, hs⟩ := L.lower_damage_iff.mp hd
      exact (not_lt.mpr (hl hp hr hn)) hs
    · apply le_of_not_gt
      intro hd
      obtain ⟨hp, hr, hn, hs⟩ := L.upper_damage_iff.mp hd
      exact (not_lt.mpr (hu hp hr hn)) hs

end LeafArcData

/-- A collection of scalar records. The graph construction in
`GraphLeaf.scalarLeaf` supplies these from one globally compatible leaf. -/
structure PeelRoundLeaf (Arc : Type*) (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] where
  arcData : Arc → LeafArcData 𝕜

namespace PeelRoundLeaf

variable {Arc : Type*} (L : PeelRoundLeaf Arc 𝕜)

def Good : Prop := ∀ a : Arc, (L.arcData a).Good

def LevelOneSafe : Prop :=
  ∀ a : Arc, (L.arcData a).LevelOneSafe (L.arcData a).α

def CoupledSafe : Prop := ∀ a : Arc, (L.arcData a).CoupledSafe

/-- Full all-arcs statement of corrected Theorem F′. -/
theorem correctedTheoremF :
    (∀ a : Arc, (L.arcData a).d1 < (L.arcData a).trueDeviation →
      (L.arcData a).onP1 = true ∧
      (L.arcData a).onP2 = true ∧
      0 < (L.arcData a).w ∧
      (L.arcData a).e2 - (L.arcData a).w < (L.arcData a).σ ∧
      (L.arcData a).e3 - (L.arcData a).w < (L.arcData a).α) ∧
    (∀ a : Arc, (L.arcData a).trueDeviation < -(L.arcData a).d1 →
      (L.arcData a).onP1 = false ∧
      (L.arcData a).onP2 = false ∧
      0 < (L.arcData a).ell ∧
      (L.arcData a).σ < (L.arcData a).ell - (L.arcData a).e2 ∧
      (L.arcData a).α < (L.arcData a).ell - (L.arcData a).e3) ∧
    (∀ a : Arc,
      (L.arcData a).e3 <
        ((L.arcData a).e3 - (L.arcData a).w) -
          ((L.arcData a).ell - (L.arcData a).e3)) ∧
    (∀ a : Arc,
      (L.arcData a).LevelOneSafe (-(L.arcData a).f) ∨
      (L.arcData a).LevelOneSafe ((L.arcData a).e3 - (L.arcData a).f)) ∧
    (∀ (a : Arc) (r : 𝕜), 0 ≤ r → r < (L.arcData a).e2 →
      (L.arcData a).LevelTwoSafe (-r) ∨
      (L.arcData a).LevelTwoSafe ((L.arcData a).e2 - r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun a => (L.arcData a).upper_damage_necessity
  · exact fun a => (L.arcData a).lower_damage_necessity
  · exact fun a => (L.arcData a).levelOne_width
  · exact fun a => (L.arcData a).levelOne_local_choice
  · exact fun a _ hr0 hr2 => (L.arcData a).levelTwo_adjacent_choice hr0 hr2

theorem good_of_levelOne_safe (hsafe : L.LevelOneSafe) : L.Good :=
  fun a => (L.arcData a).good_of_levelOne_safe (hsafe a)

theorem good_of_coupled_safe (hsafe : L.CoupledSafe) : L.Good :=
  fun a => (L.arcData a).good_of_coupled_safe (hsafe a)

end PeelRoundLeaf

/-- Generic scalar existence schema. The graph version of B11a is
`CoupledFeasibility` in TheoremFGraph.lean. -/
def UniversalCoupledFeasibility
    {Instance Flow Leaf Arc : Type*}
    (leafData : Instance → Flow → Leaf → PeelRoundLeaf Arc 𝕜) : Prop :=
  ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
    (leafData I x leaf).CoupledSafe

/-- B11, exact conditional form: global feasibility of the level-1
constrained rounding implies a good leaf. -/
theorem levelOne_constrained_rounding_reduction
    {Instance Flow Leaf Arc : Type*}
    (leafData : Instance → Flow → Leaf → PeelRoundLeaf Arc 𝕜)
    (hfeasible :
      ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
        (leafData I x leaf).LevelOneSafe) :
    ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
      (leafData I x leaf).Good := by
  intro I x
  obtain ⟨leaf, hs⟩ := hfeasible I x
  exact ⟨leaf, (leafData I x leaf).good_of_levelOne_safe hs⟩

/-- Scalar consequence of the supplied mixed inequalities. -/
theorem coupled_constrained_rounding_reduction
    {Instance Flow Leaf Arc : Type*}
    (leafData : Instance → Flow → Leaf → PeelRoundLeaf Arc 𝕜)
    (hfeasible :
      ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
        (leafData I x leaf).CoupledSafe) :
    ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
      (leafData I x leaf).Good := by
  intro I x
  obtain ⟨leaf, hs⟩ := hfeasible I x
  exact ⟨leaf, (leafData I x leaf).good_of_coupled_safe hs⟩

/-- B11 restated directly from the named B11a premise. -/
theorem good_leaf_of_universalCoupledFeasibility
    {Instance Flow Leaf Arc : Type*}
    (leafData : Instance → Flow → Leaf → PeelRoundLeaf Arc 𝕜)
    (hfeasible : UniversalCoupledFeasibility leafData) :
    ∀ (I : Instance) (x : Flow), ∃ leaf : Leaf,
      (leafData I x leaf).Good :=
  coupled_constrained_rounding_reduction leafData hfeasible

namespace OriginalTextCounterexamples

/-- Exact counterexample to the original unconditional
`w + ℓ ≤ ρ₂ - ρ₁` assertion. -/
theorem old_window_sum_bound_is_false :
    ¬ upperWindow (1 / 4 : ℚ) (1 / 2) 0 0
        + lowerWindow (1 / 4 : ℚ) (1 / 2) 0 0
      ≤ (1 / 2 : ℚ) - 1 / 4 := by
  norm_num [upperWindow, lowerWindow]

/-- The original "nearest grid point" gloss is false: the condition
`f < w` forces the lower direction although the upper grid point is
strictly closer. -/
theorem nearest_grid_gloss_is_false :
    let e3 : ℚ := 1
    let f : ℚ := 4 / 5
    let w : ℚ := upperWindow 0 (9 / 10) 0 0
    f < w ∧ e3 - f < f := by
  norm_num [upperWindow]

/-- Joint offsets can be one full e₂ apart; their gap need not be bounded
by `e₂ - e₃`.  Here `e₂ = 3`, `e₃ = 1`. -/
theorem old_joint_gap_bound_is_false :
    ¬ |(9 / 5 : ℚ) - (-6 / 5)| ≤ (3 : ℚ) - 1 := by
  norm_num

/-- A valid scalar leaf at the `e₂=e₃` nonnegativity boundary.  It is the
arc state obtained from `x'=1/10`, stage-A value `z=1`, a P₃ peel on the
arc, and post-peel/stage-B value `g=0`. -/
def boundaryLeaf : LeafArcData ℚ where
  e1 := 1
  e2 := 1
  e3 := 1
  ρ1 := 1 / 5
  ρ2 := 1 / 5
  p1 := 0
  p2 := 0
  f := 1 / 10
  α := 9 / 10
  β := 0
  σ := 9 / 10
  h := 0
  q := 1
  n := 0
  onP1 := false
  onP2 := false
  e3_pos := by norm_num
  e3_le_e2 := by norm_num
  e1_eq := by norm_num
  q_pos := by norm_num
  h_eq := by norm_num
  n_le_q := by norm_num
  onP1_support := by simp
  full_forced := by norm_num
  ρ1_nonneg := by norm_num
  ρ2_nonneg := by norm_num
  ρ2_lt_e3 := by norm_num
  demand_order := by norm_num
  p1_nonneg := by norm_num
  p1_le_one := by norm_num
  p2_nonneg := by norm_num
  p2_le_one := by norm_num
  f_nonneg := by norm_num
  f_lt_e3 := by norm_num
  alpha_choice := by norm_num
  beta_lower := by norm_num
  beta_upper := by norm_num
  sigma_eq := by norm_num

/-- Thus an actual fixed-leaf joint offset need not lie in the level-2
window, even though the abstract interval is wider than one e₂ spacing. -/
theorem fixed_leaf_joint_window_claim_is_false :
    ¬boundaryLeaf.LevelTwoSafe boundaryLeaf.σ := by
  norm_num [boundaryLeaf, LeafArcData.LevelTwoSafe, LeafArcData.ell,
    LeafArcData.w, lowerWindow, upperWindow]

/-- The same boundary leaf is harmless because neither P₁ nor P₂ uses the
arc; this is exactly why the mixed B11 condition must retain sharing data. -/
theorem boundary_leaf_is_good : boundaryLeaf.Good := by
  apply boundaryLeaf.good_of_coupled_safe
  constructor
  · intro hP1
    simp [boundaryLeaf] at hP1
  · intro _
    norm_num [boundaryLeaf, LeafArcData.ell, lowerWindow]

end OriginalTextCounterexamples

end Msverify.EstablishedBounds.TheoremF
