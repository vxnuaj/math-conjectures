/-
Weighted original path lists and their exact conditional probabilities.
Weights are given as positive integers in demand units of 1/r.
-/
import Msverify.K3.Q2.Controls.Checks

namespace Msverify.K3.Q2.Controls

open Crossing JointFractional Selectors

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {G : Sample V A} {r : ℕ} {w : Fin 3 → Mixture A} {a : A}

structure Original (G : Sample V A) (r : ℕ) (w : Fin 3 → Mixture A) : Prop where
  pos : 0 < r
  paths : ∀ i, ∀ p ∈ w i, 0 < p.1 ∧ p.2 ∈ G.tab (G.t i)
  demands : ∀ i, (weight (w i) : ℤ) = G.d i * (r : ℤ)
  flows : ∀ i e, mass (w i) e * G.D = G.d i * (r : ℤ) * G.u i e

omit [Fintype V] in
theorem Original.demands_eq (o : Original G r w) (h : G.Sound) (i) :
    (weight (w i) : ℝ) / r = h.K.demand i := by
  rw [div_eq_iff (show (r : ℝ) ≠ 0 by exact_mod_cast o.pos.ne')]
  change _ = (G.d i : ℝ) * r
  exact_mod_cast o.demands i

omit [Fintype V] in
theorem Original.commodity (o : Original G r w) (h : G.Sound) (i) (e : A) :
    scaled r (w i) e = h.X.commodity i e := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast o.pos
  have hf : (mass (w i) e : ℝ) * G.D = G.d i * (r : ℝ) * G.u i e := by
    exact_mod_cast o.flows i e
  change (mass (w i) e : ℝ) / r = (G.d i : ℝ) / G.D * G.u i e
  field_simp [hr.ne', h.Dpos.ne']
  linarith

def kept (w : Fin 3 → Mixture A) (a : A) (i : Fin 3) :=
  (w i).filter (fun p => decide (a ∈ p.2))

noncomputable def conditional (w : Fin 3 → Mixture A) (a : A) (i : Fin 3) :=
  scaled (weight (kept w a i)) (kept w a i)

structure Anchor (G : Sample V A) (r : ℕ) (w : Fin 3 → Mixture A) (a : A) : Prop
    extends Original G r w where
  high : G.rules.lower a = 3
  used : ∀ i, (weight (kept w a i) : ℤ) = mass (w i) a
  hit : ∀ i, mass (kept w a i) a = mass (w i) a
  positive : ∀ i, 0 < weight (kept w a i)
  moved : ∀ i, mass (w i) a < (weight (w i) : ℤ)

omit [Fintype V] in
theorem Anchor.unit (o : Anchor G r w a) (h : G.Sound) (i) :
    RealSTFlow G.tail G.head G.s (G.t i) 1 (conditional w a i) := by
  have hh := h.table.scaled_flow (w := kept w a i) (i := i)
    (fun p hp => (o.paths i p (List.mem_filter.mp hp).1).2) (weight (kept w a i))
  rw [div_self (show (weight (kept w a i) : ℝ) ≠ 0 by exact_mod_cast (o.positive i).ne')] at hh
  exact hh

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem Anchor.at_anchor (o : Anchor G r w a) (i) : conditional w a i a = 1 := by
  rw [conditional, scaled, o.hit, ← o.used, Int.cast_natCast]
  exact div_self (by exact_mod_cast (o.positive i).ne')

omit [Fintype V] in
theorem Anchor.original_lt (o : Anchor G r w a) (h : G.Sound) (i) :
    h.X.normalized i a < 1 := by
  rw [K3FractionalFlow.normalized, ← o.commodity h, div_lt_iff₀ (h.K.demand_pos i), one_mul,
    ← o.demands_eq h, scaled]
  have hr : 0 < (r : ℝ) := by exact_mod_cast o.pos
  exact (div_lt_div_iff_of_pos_right hr).mpr (by exact_mod_cast o.moved i)

omit [Fintype V] in
theorem Anchor.formula (o : Anchor G r w a) (h : G.Sound) (i) (e : A) :
    0 < h.X.commodity i a ∧
    conditional w a i e = scaled r (kept w a i) e / h.X.commodity i a := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast o.pos
  have hm : 0 < (weight (kept w a i) : ℝ) := by exact_mod_cast o.positive i
  rw [← o.commodity h, conditional, scaled, scaled, scaled, ← o.used, Int.cast_natCast]
  exact ⟨div_pos hm hr, by field_simp⟩

/-- Common numerical data of the three literal anchor controls. -/
structure Standard (G : Sample V A) (r : ℕ) (w : Fin 3 → Mixture A) (a : A) : Prop
    extends Anchor G r w a where
  d : ∀ i, G.d i = ![9,8,5] i
  mass_row : ∀ i, 2 * mass (w i) a = ![17,15,9] i * (r : ℤ)
  aggregate : 2 * G.original a = 41 * G.D
  rounded : 144 * (G.d 2 * G.normalized a) = 2003 * G.D

omit [Fintype V] in
theorem Standard.window (o : Standard G r w a) (h : G.Sound) :
    h.X.aggregate a = 41 / 2 ∧ h.X.roundedAggregate a = 2003 / 144 ∧
    h.X.lowerWindow a = 373 / 144 ∧ h.X.undiscountedLower a = 3 := by
  have ha : h.X.aggregate a = 41 / 2 := by
    rw [h.aggregate_eq, div_eq_div_iff h.Dpos.ne' (by norm_num)]
    have hx : 2 * (G.original a : ℝ) = 41 * G.D := by exact_mod_cast o.aggregate
    linarith
  have hb : h.X.roundedAggregate a = 2003 / 144 := by
    rw [h.rounded_eq, div_eq_div_iff h.Dpos.ne' (by norm_num)]
    have hx : 144 * ((G.d 2 : ℝ) * G.normalized a) = 2003 * G.D := by exact_mod_cast o.rounded
    linarith
  have hr : h.K.rho1 = 4 := by
    rw [K3Instance.rho1, K3Instance.e1, h.q_one, h.e2_eq]
    change (G.d 0 : ℝ) - _ = 4
    rw [o.d, o.d]
    change ((9 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 4
    norm_num
  have hh := h.X.rounded_add_lower_eq_max_of_q_one h.q_one a
  rw [ha, hb, hr] at hh
  norm_num [max_def] at hh
  rw [h.lower_eq]
  exact ⟨ha,hb,by linarith,o.high⟩

omit [Fintype V] in
theorem Standard.amount (o : Standard G r w a) (h : G.Sound) (i) :
    h.X.commodity i a = ((![17,15,9] i : ℤ) : ℝ) / 2 := by
  rw [← o.commodity h, scaled, div_eq_div_iff
    (show (r : ℝ) ≠ 0 by exact_mod_cast o.pos.ne') (by norm_num)]
  rw [mul_comm]
  exact_mod_cast o.mass_row i

end Msverify.K3.Q2.Controls
