/-
Integer certificates for literal Q2 examples. The entries uᵢ are D times
the normalized flows. Derived classes and lower counts are checked
against the actual real K3FractionalFlow at every arc.
-/
import Msverify.K3.Q2.Crossing.Census
import Msverify.K3.Q2.EntryCount
import Msverify.K3.Q2.FixedCarrier

namespace Msverify.K3.Q2.Selectors

open Crossing JointFractional

structure Sample (V A : Type*) where
  tail : A → V
  head : A → V
  s : V
  t : Fin 3 → V
  d : Fin 3 → ℤ
  D : ℤ
  u : Fin 3 → A → ℤ
  rules : Rules A
  arcs : List A
  tab : V → List (List A)

namespace Sample

variable {V A : Type*} (G : Sample V A)

/-- Numerator of the original aggregate in units of 1/D. -/
def original (a : A) : ℤ :=
  G.d 0 * G.u 0 a + G.d 1 * G.u 1 a + G.d 2 * G.u 2 a

def normalized (a : A) : ℤ := G.u 0 a + G.u 1 a + G.u 2 a

/-- Numerator inside the ceiling. The denominator is d₃ D. -/
def window (a : A) : ℤ :=
  max 0 (max (G.d 2 * G.normalized a) (G.original a - G.D * (G.d 0 - G.d 2)) -
    G.d 2 * G.D)

variable [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

structure Sound : Prop where
  dag : IsRankedDAG G.tail G.head
  ne : ∀ i, G.t i ≠ G.s
  distinct : ∀ i j, G.t i = G.t j → i = j
  positive : 0 < G.D
  ordered : 0 < G.d 2 ∧ G.d 2 < G.d 1 ∧ G.d 1 ≤ G.d 0 ∧ G.d 0 < 2 * G.d 2
  nonneg : ∀ i a, 0 ≤ G.u i a
  balance : ∀ i v, div G.tail G.head (G.u i) v = endpointBalance G.s (G.t i) G.D v
  thin : ∀ a, a ∈ G.rules.thin ↔ G.original a < G.d 2 * G.D
  mid : ∀ a, a ∈ G.rules.mid ↔
    G.d 2 * G.D ≤ G.original a ∧ G.original a < G.d 1 * G.D
  lower : ∀ a, (G.rules.lower a - 1) * (G.d 2 * G.D) < G.window a ∧
    G.window a ≤ G.rules.lower a * (G.d 2 * G.D)
  covers : ∀ a, a ∉ G.rules.active → G.rules.lower a ≤ 0
  all : ∀ a, a ∈ G.arcs
  nodup : G.arcs.Nodup
  table : Table G.tail G.head G.s G.t G.tab

namespace Sound

variable {G}

omit [Fintype V] [DecidableEq A] in
theorem demands (h : G.Sound) (i : Fin 3) : 0 < (G.d i : ℝ) := by
  have hh := h.ordered
  have hi : 0 < G.d i := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  exact_mod_cast hi

noncomputable def K (h : G.Sound) : K3Instance G.tail G.head where
  source := G.s
  terminal := G.t
  demand := fun i => (G.d i : ℝ)
  dag := h.dag
  terminal_ne_source := h.ne
  demand_pos := h.demands
  demand_order₁₂ := by exact_mod_cast h.ordered.2.2.1
  demand_order₂₃ := by exact_mod_cast h.ordered.2.1.le

omit [Fintype V] [DecidableEq A] in
theorem Dpos (h : G.Sound) : 0 < (G.D : ℝ) := by exact_mod_cast h.positive

omit [Fintype V] [DecidableEq A] in
theorem m_one (h : G.Sound) : h.K.m = 1 := by
  have h2 : 0 < h.K.d3 := h.demands 2
  have h21 : (G.d 2 : ℝ) < G.d 1 := by exact_mod_cast h.ordered.2.1
  have h10 : (G.d 1 : ℝ) ≤ G.d 0 := by exact_mod_cast h.ordered.2.2.1
  have h02 : (G.d 0 : ℝ) < 2 * G.d 2 := by exact_mod_cast h.ordered.2.2.2
  rw [K3Instance.m, Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  simp only [K3Instance.d2, K3Instance.d3, K, Int.cast_one]
  constructor <;> linarith

omit [Fintype V] [DecidableEq A] in
theorem e2_eq (h : G.Sound) : h.K.e2 = (G.d 2 : ℝ) := by
  rw [K3Instance.e2, h.m_one, Int.cast_one, one_mul]
  rfl

omit [Fintype V] [DecidableEq A] in
theorem q_one (h : G.Sound) : h.K.q = 1 := by
  have h2 := h.demands 2
  have h21 : (G.d 2 : ℝ) < G.d 1 := by exact_mod_cast h.ordered.2.1
  have h10 : (G.d 1 : ℝ) ≤ G.d 0 := by exact_mod_cast h.ordered.2.2.1
  have h02 : (G.d 0 : ℝ) < 2 * G.d 2 := by exact_mod_cast h.ordered.2.2.2
  rw [K3Instance.q, h.e2_eq, Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]
  simp only [K3Instance.d1, K, Int.cast_one]
  constructor <;> linarith

omit [Fintype V] [DecidableEq A] in
theorem openRegime (h : G.Sound) : h.K.OpenRegime := by
  rw [K3Instance.OpenRegime, K3Instance.rho2, h.e2_eq, sub_pos]
  change (G.d 2 : ℝ) < G.d 1
  exact_mod_cast h.ordered.2.1

noncomputable def X (h : G.Sound) : K3FractionalFlow G.tail G.head h.K where
  commodity i a := ((G.d i : ℝ) / G.D) * G.u i a
  nonneg i a := mul_nonneg (div_nonneg (h.demands i).le h.Dpos.le)
    (by exact_mod_cast h.nonneg i a)
  divergence i v := by
    rw [div_const_mul, div_intCast, h.balance]
    simp only [endpointBalance, realEndpointBalance, K]
    split_ifs <;> push_cast <;> field_simp [h.Dpos.ne'] <;> ring

omit [Fintype V] [DecidableEq A] in
theorem normalized_eq (h : G.Sound) (i : Fin 3) (a : A) :
    h.X.normalized i a = (G.u i a : ℝ) / G.D := by
  change (G.d i : ℝ) / G.D * G.u i a / G.d i = _
  field_simp [(h.demands i).ne']

omit [Fintype V] [DecidableEq A] in
theorem aggregate_eq (h : G.Sound) (a : A) :
    h.X.aggregate a = (G.original a : ℝ) / G.D := by
  rw [K3FractionalFlow.aggregate, Fin.sum_univ_three]
  simp only [X, original]
  push_cast
  ring

omit [Fintype V] [DecidableEq A] in
theorem full_support (h : G.Sound) (hp : ∀ a, 0 < G.original a) :
    ∀ a, 0 < h.X.aggregate a := fun a => by
  rw [h.aggregate_eq]
  exact div_pos (by exact_mod_cast hp a) h.Dpos

omit [Fintype V] [DecidableEq A] in
theorem thin_eq (h : G.Sound) : h.X.Thin = G.rules.T := by
  funext a
  apply propext
  rw [K3FractionalFlow.Thin, h.aggregate_eq, div_lt_iff₀ h.Dpos, Rules.T, h.thin]
  change ((G.original a : ℝ) < (G.d 2 : ℝ) * G.D) ↔ _
  norm_cast

omit [Fintype V] [DecidableEq A] in
theorem mid_eq (h : G.Sound) : h.X.Mid = G.rules.M := by
  funext a
  apply propext
  rw [K3FractionalFlow.Mid, h.aggregate_eq, le_div_iff₀ h.Dpos, div_lt_iff₀ h.Dpos,
    Rules.M, h.mid]
  change ((G.d 2 : ℝ) * G.D ≤ (G.original a : ℝ) ∧ (G.original a : ℝ) < (G.d 1 : ℝ) * G.D) ↔ _
  norm_cast

omit [Fintype V] [DecidableEq A] in
theorem rounded_eq (h : G.Sound) (a : A) :
    h.X.roundedAggregate a = ((G.d 2 : ℝ) * G.normalized a) / G.D := by
  rw [K3FractionalFlow.roundedAggregate, h.normalized_eq, h.normalized_eq,
    K3Instance.e1, h.q_one, h.e2_eq, Int.cast_one]
  change 1 * (G.d 2 : ℝ) * _ + _ + (G.d 2 : ℝ) / G.D * G.u 2 a = _
  unfold normalized
  push_cast
  ring

omit [Fintype V] in
theorem lower_eq (h : G.Sound) : h.X.undiscountedLower = G.rules.lower := by
  funext a
  have hc : h.K.c = (G.d 2 : ℝ) := h.e2_eq
  have hr : h.K.rho1 = (G.d 0 : ℝ) - G.d 2 := by
    rw [K3Instance.rho1, K3Instance.e1, h.q_one, h.e2_eq, Int.cast_one, one_mul]
    rfl
  have he : (G.original a : ℝ) / G.D - ((G.d 0 : ℝ) - G.d 2) =
      ((G.original a : ℝ) - G.D * ((G.d 0 : ℝ) - G.d 2)) / G.D := by
    field_simp [h.Dpos.ne']
  have hid : max 0 (h.X.roundedAggregate a + h.X.lowerWindow a - h.K.c) / h.K.c =
      (G.window a : ℝ) / ((G.d 2 : ℝ) * G.D) := by
    rw [h.X.rounded_add_lower_eq_max_of_q_one h.q_one, h.rounded_eq, h.aggregate_eq,
      hr, hc, he, max_div_div_right h.Dpos.le]
    unfold window
    push_cast
    generalize max ((G.d 2 : ℝ) * G.normalized a)
      ((G.original a : ℝ) - G.D * ((G.d 0 : ℝ) - G.d 2)) = z
    by_cases hz : z ≤ (G.d 2 : ℝ) * G.D
    · rw [max_eq_left (sub_nonpos.mpr ((div_le_iff₀ h.Dpos).mpr hz)),
        max_eq_left (sub_nonpos.mpr hz), zero_div, zero_div]
    · have hz' := le_of_not_ge hz
      rw [max_eq_right (sub_nonneg.mpr ((le_div_iff₀ h.Dpos).mpr hz')),
        max_eq_right (sub_nonneg.mpr hz')]
      field_simp [h.Dpos.ne', (h.demands 2).ne']
  rw [K3FractionalFlow.undiscountedLower, hid, Int.ceil_eq_iff,
    lt_div_iff₀ (mul_pos (h.demands 2) h.Dpos), div_le_iff₀ (mul_pos (h.demands 2) h.Dpos)]
  exact_mod_cast h.lower a

theorem carrier_iff (h : G.Sound)
    (N : A → ℤ) (P : DirectedPath G.tail G.head G.s (G.t 2)) :
    Foundation.CarrierPathFeasible h.X P N ↔
      ∃ p : Routing G.tail G.head G.s G.t, p 2 = P ∧ pathLoad p = N ∧
        PathFeasible G.tail G.head G.s G.t G.rules.T G.rules.M G.rules.lower p := by
  rw [carrierPath_iff_triple h.X h.q_one, h.thin_eq, h.mid_eq, h.lower_eq]
  rfl

end Sound

end Sample

end Msverify.K3.Q2.Selectors
