/-
# Counterexamples.lean — exact Stage 4 refutations

This file verifies the finite rational certificates for H04, H06, H07,
H16, H18, H21, and the precise pattern-matrix claim H28.
-/
import Msverify.K3.Historical.Proofs

namespace Msverify.K3.Historical.Counterexamples

noncomputable section

namespace H04

inductive Vertex
  | s | A | B | C | D | E | F | t1 | t2
  deriving DecidableEq, Fintype

inductive Arc
  | a0 | a1 | a2 | a3 | a4 | a5
  | a6 | a7 | a8 | a9 | a10 | a11
  deriving DecidableEq, Fintype

open Vertex Arc

def tail : Arc → Vertex
  | a0 => s | a1 => s | a2 => A | a3 => B
  | a4 => B | a5 => C | a6 => C | a7 => D
  | a8 => D | a9 => E | a10 => E | a11 => F

def head : Arc → Vertex
  | a0 => A | a1 => B | a2 => D | a3 => D
  | a4 => C | a5 => F | a6 => E | a7 => E
  | a8 => F | a9 => t2 | a10 => t1 | a11 => t1

def rank : Vertex → Nat
  | s => 0
  | A | B => 1
  | C | D => 2
  | E | F => 3
  | t1 | t2 => 4

theorem graph_is_acyclic : IsRankedDAG tail head := by
  refine ⟨rank, ?_⟩
  intro a
  cases a <;> decide

abbrev Commodity := Fin 2

def terminal : Commodity → Vertex
  | ⟨0, _⟩ => t1
  | ⟨1, _⟩ => t2

def commodity (i : Commodity) : Arc → ℝ :=
  match i with
  | ⟨0, _⟩ => fun
      | a0 | a2 | a8 => 27 / 5
      | a1 | a4 => 8 / 5
      | a5 => 5 / 4
      | a6 | a10 => 7 / 20
      | a11 => 133 / 20
      | _ => 0
  | ⟨1, _⟩ => fun
      | a1 | a4 | a6 | a9 => 7
      | _ => 0

def x : Arc → ℝ
  | a0 | a2 | a8 => 27 / 5
  | a1 | a4 => 43 / 5
  | a3 | a7 => 0
  | a5 => 5 / 4
  | a6 => 147 / 20
  | a9 => 7
  | a10 => 7 / 20
  | a11 => 133 / 20

theorem commodity_nonnegative : ∀ i a, 0 ≤ commodity i a := by
  intro i a
  fin_cases i <;> fin_cases a <;> norm_num [commodity]

theorem x_is_aggregate :
    ∀ a, x a = ∑ i : Commodity, commodity i a := by
  intro a
  fin_cases a <;>
    norm_num [x, commodity, Fin.sum_univ_succ]

inductive Path1
  | ADEt1 | ADFt1 | BDEt1 | BDFt1 | BCFt1 | BCEt1
  deriving DecidableEq, Fintype

inductive Path2
  | ADEt2 | BDEt2 | BCEt2
  deriving DecidableEq, Fintype

def path1Arcs : Path1 → Finset Arc
  | .ADEt1 => {a0, a2, a7, a10}
  | .ADFt1 => {a0, a2, a8, a11}
  | .BDEt1 => {a1, a3, a7, a10}
  | .BDFt1 => {a1, a3, a8, a11}
  | .BCFt1 => {a1, a4, a5, a11}
  | .BCEt1 => {a1, a4, a6, a10}

def path2Arcs : Path2 → Finset Arc
  | .ADEt2 => {a0, a2, a7, a9}
  | .BDEt2 => {a1, a3, a7, a9}
  | .BCEt2 => {a1, a4, a6, a9}

def routingLoad (p1 : Path1) (p2 : Path2) (a : Arc) : ℝ :=
  7 * (if a ∈ path1Arcs p1 then 1 else 0) +
  7 * (if a ∈ path2Arcs p2 then 1 else 0)

def potential (p1 : Path1) (p2 : Path2) : ℝ :=
  ∑ a, (routingLoad p1 p2 a - x a) ^ 2

def current1 : Path1 := .BCFt1
def current2 : Path2 := .ADEt2

private theorem sum_arc (f : Arc → ℝ) :
    (∑ a, f a) =
      f a0 + f a1 + f a2 + f a3 + f a4 + f a5 +
      f a6 + f a7 + f a8 + f a9 + f a10 + f a11 := by
  rw [show (Finset.univ : Finset Arc) =
      {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11} by
        decide]
  simp
  ring

theorem current_potential :
    potential current1 current2 = 17573 / 100 := by
  unfold potential
  rw [sum_arc]
  simp [routingLoad, current1, current2,
    path1Arcs, path2Arcs, x]
  norm_num

theorem every_first_commodity_move_increases :
    ∀ p1, p1 ≠ current1 →
      potential current1 current2 < potential p1 current2 := by
  intro p1 hp
  cases p1 <;> try { exact (hp rfl).elim }
  all_goals
    unfold potential
    rw [sum_arc, sum_arc]
    simp [routingLoad, current1, current2,
      path1Arcs, path2Arcs, x]
    norm_num

theorem every_second_commodity_move_increases :
    ∀ p2, p2 ≠ current2 →
      potential current1 current2 < potential current1 p2 := by
  intro p2 hp
  cases p2 <;> try { exact (hp rfl).elim }
  all_goals
    unfold potential
    rw [sum_arc, sum_arc]
    simp [routingLoad, current1, current2,
      path1Arcs, path2Arcs, x]
    norm_num

theorem final_box_is_violated :
    x a6 - routingLoad current1 current2 a6 = 7 + 7 / 20 ∧
    7 < x a6 - routingLoad current1 current2 a6 := by
  simp [x, routingLoad, current1, current2,
    path1Arcs, path2Arcs]
  norm_num

/-- **H04 exact refutation.** -/
theorem strict_local_minimum_claim_is_false :
    (∀ p1, p1 ≠ current1 →
      potential current1 current2 < potential p1 current2) ∧
    (∀ p2, p2 ≠ current2 →
      potential current1 current2 < potential current1 p2) ∧
    ¬(∀ a, |routingLoad current1 current2 a - x a| ≤ 7) := by
  refine ⟨every_first_commodity_move_increases,
    every_second_commodity_move_increases, ?_⟩
  intro h
  have := h a6
  simp [x, routingLoad, current1, current2,
    path1Arcs, path2Arcs] at this
  norm_num at this

end H04

namespace H06

abbrev Arc := Fin 6

def x : Arc → ℝ := ![7, 4, 0, 3, 4, 5]
def xp : Arc → ℝ := ![6, 3, 0, 3, 3, 3]
def ye : Arc → ℝ := ![12, 6, 3, 3, 0, 0]
def yd : Arc → ℝ := ![16, 8, 5, 3, 0, 0]
def c4Upper : Arc → ℝ := ![6, 6, 3, 3, 0, 0]

def C4Good : Prop :=
  ∀ a, (-6 : ℝ) ≤ ye a - xp a ∧ ye a - xp a ≤ c4Upper a

theorem routing_is_c4_good : C4Good := by
  intro a
  fin_cases a <;>
    norm_num [ye, xp, c4Upper, Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem routing_is_not_final_good :
    ¬(∀ a, |yd a - x a| ≤ (8 : ℝ)) := by
  intro h
  have := h 0
  norm_num [yd, x, Matrix.cons_val_zero, Matrix.cons_val_one] at this

/-- **H06 exact refutation.** -/
theorem l_c4_is_false :
    C4Good ∧ ¬(∀ a, |yd a - x a| ≤ (8 : ℝ)) :=
  ⟨routing_is_c4_good, routing_is_not_final_good⟩

end H06

namespace H07

abbrev Arc := Fin 5

def x : Arc → ℝ := ![17 / 2, 17 / 2, 8, 5, 4]
def xp : Arc → ℝ := ![8, 8, 8, 4, 4]
def yeA : Arc → ℝ := ![16, 0, 8, 4, 4]
def yeB : Arc → ℝ := ![0, 16, 8, 4, 4]
def ydA : Arc → ℝ := ![17, 0, 8, 5, 4]
def ydB : Arc → ℝ := ![0, 17, 8, 5, 4]
def upperA : Arc → ℝ := ![8, 0, 8, 4, 4]
def upperB : Arc → ℝ := ![0, 8, 8, 4, 4]

def C4Good (ye upper : Arc → ℝ) : Prop :=
  ∀ a, (-8 : ℝ) ≤ ye a - xp a ∧ ye a - xp a ≤ upper a

theorem both_members_c4_good :
    C4Good yeA upperA ∧ C4Good yeB upperB := by
  constructor <;> intro a <;> fin_cases a <;>
    norm_num [C4Good, yeA, yeB, xp, upperA, upperB,
      Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rounded_barycenter :
    ∀ a, ((1 / 2 : ℝ) * yeA a + (1 / 2 : ℝ) * yeB a) = xp a := by
  intro a
  fin_cases a <;>
    norm_num [yeA, yeB, xp, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem both_members_damaged :
    (∃ a, 8 < |ydA a - x a|) ∧
    (∃ a, 8 < |ydB a - x a|) := by
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;>
    norm_num [ydA, ydB, x, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **H07 exact refutation.**  A valid half-half mixture has damaged
weight one. -/
theorem a1_lt_one_is_false :
    C4Good yeA upperA ∧ C4Good yeB upperB ∧
    (∀ a, ((1 / 2 : ℝ) * yeA a + (1 / 2 : ℝ) * yeB a) = xp a) ∧
    (∃ a, 8 < |ydA a - x a|) ∧
    (∃ a, 8 < |ydB a - x a|) :=
  ⟨both_members_c4_good.1, both_members_c4_good.2,
    rounded_barycenter, both_members_damaged.1, both_members_damaged.2⟩

end H07

namespace H16

inductive Arc
  | a | b | c | d
  deriving DecidableEq, Fintype

inductive P3Choice
  | direct | via
  deriving DecidableEq, Fintype

open Arc P3Choice

def xp : Arc → ℝ
  | a => 6 | b => 9 / 2 | c | d => 3 / 2

def upperWindow : Arc → ℝ
  | a => 1 | b => 0 | c | d => 2

def lowerWindow : Arc → ℝ
  | b => 1
  | _ => 0

def onP3 : P3Choice → Arc → ℝ
  | direct, c => 1
  | via, b | via, d => 1
  | _, _ => 0

def Carrier (g : Arc → ℝ) : Prop :=
  (∀ z, 0 ≤ g z) ∧
  g a = 6 ∧
  g b - g d = 3 ∧
  g c + g d = 0

def SStar (g : Arc → ℝ) (p3 : P3Choice) : Prop :=
  Carrier g ∧
  ∀ z,
    lowerWindow z - 3 ≤ g z + 3 * onP3 p3 z - xp z ∧
    g z + 3 * onP3 p3 z - xp z ≤ 3 - upperWindow z

theorem carrier_forces_exclusive_zero
    {g : Arc → ℝ} (hg : Carrier g) :
    g c = 0 ∧ g d = 0 := by
  rcases hg with ⟨hnonneg, _, _, hsum⟩
  have hc := hnonneg c
  have hd := hnonneg d
  constructor <;> linarith

/-- **H16 exact refutation.** -/
theorem sstar_is_false : ¬∃ g p3, SStar g p3 := by
  rintro ⟨g, p3, hg⟩
  have hz := carrier_forces_exclusive_zero hg.1
  cases p3 with
  | direct =>
      have hu := (hg.2 c).2
      norm_num [onP3, xp, upperWindow, hz.1] at hu
  | via =>
      have hu := (hg.2 d).2
      norm_num [onP3, xp, upperWindow, hz.2] at hu

end H16

namespace H18H21

inductive Arc
  | a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7
  deriving DecidableEq, Fintype

inductive P3Choice
  | direct | via
  deriving DecidableEq, Fintype

open Arc P3Choice

def lower : P3Choice → Arc → ℤ
  | direct, a0 => 5
  | direct, a1 => 0
  | direct, a2 => 1
  | direct, a3 => 0
  | direct, a4 => 3
  | direct, a5 => 0
  | direct, a6 => 4
  | direct, a7 => 6
  | via, a0 => 4
  | via, a1 => 1
  | via, a2 => 1
  | via, a3 => 0
  | via, a4 => 2
  | via, a5 => 0
  | via, a6 => 4
  | via, a7 => 6

def upper : P3Choice → Arc → ℤ
  | direct, a0 => 6
  | direct, a1 => 1
  | direct, a2 => 1
  | direct, a3 => 0
  | direct, a4 => 4
  | direct, a5 => 0
  | direct, a6 => 4
  | direct, a7 => 6
  | via, a0 => 5
  | via, a1 => 2
  | via, a2 => 1
  | via, a3 => 0
  | via, a4 => 3
  | via, a5 => 0
  | via, a6 => 4
  | via, a7 => 6

def witnessCapacity (p3 : P3Choice) : ℤ :=
  upper p3 a2 + upper p3 a6 - lower p3 a7

def witnessDeficit (p3 : P3Choice) : ℤ :=
  0 - witnessCapacity p3

def repairableExits (p3 : P3Choice) : Finset Arc :=
  ({a2, a6} : Finset Arc).filter fun a => upper p3 a = 0

theorem exact_witness_values :
    ∀ p3,
      witnessCapacity p3 = -1 ∧
      witnessDeficit p3 = 1 ∧
      repairableExits p3 = ∅ := by
  intro p3
  cases p3 <;> decide

/-- **H18 exact refutation.** -/
theorem alpha_prime_a_is_false :
    ∀ p3,
      ((repairableExits p3).card : ℤ) < witnessDeficit p3 := by
  intro p3
  cases p3 <;> decide

def CappedCutFeasible (p3 : P3Choice) (n : Arc → ℤ) : Prop :=
  lower p3 a7 ≤ n a7 ∧
  n a2 ≤ upper p3 a2 ∧
  n a6 ≤ upper p3 a6 ∧
  0 ≤ n a2 + n a6 - n a7

theorem no_capped_cut_feasible :
    ∀ p3, ¬∃ n, CappedCutFeasible p3 n := by
  intro p3
  rintro ⟨n, hlo, h2, h6, hcut⟩
  cases p3 <;> norm_num [lower, upper] at hlo h2 h6 hcut <;> omega

/-- H21 arithmetic core. See `restricted_fails in WindowRules.lean` for the
two actual path systems and the proof that each implies this cut test. -/
theorem sl2r_and_sl2rpp_are_false :
    (∀ p3, ¬∃ n, CappedCutFeasible p3 n) ∧
    (∀ p3 (extra : (Arc → ℤ) → Prop), ¬∃ n, CappedCutFeasible p3 n ∧ extra n) :=
  ⟨no_capped_cut_feasible, fun p _ ⟨n,h,_⟩ => no_capped_cut_feasible p ⟨n,h⟩⟩

end H18H21

namespace H28

def TrianglePolytope (z : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
  z 0 + z 1 ≤ 1 ∧
  z 0 + z 2 ≤ 1 ∧
  z 1 + z 2 ≤ 1

def half : Fin 3 → ℝ := fun _ => 1 / 2

theorem half_is_feasible :
    TrianglePolytope half ∧ (∑ i, half i) = 3 / 2 := by
  constructor
  · constructor
    · intro i
      norm_num [half]
    · norm_num [half]
  · norm_num [half, Fin.sum_univ_succ]

theorem integer_objective_le_one
    (z : Fin 3 → ℤ)
    (hz : (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      z 0 + z 1 ≤ 1 ∧ z 0 + z 2 ≤ 1 ∧ z 1 + z 2 ≤ 1) :
    (∑ i, z i) ≤ 1 := by
  have h0 : z 0 = 0 ∨ z 0 = 1 := by
    have := hz.1 0
    omega
  have h1 : z 1 = 0 ∨ z 1 = 1 := by
    have := hz.1 1
    omega
  have h2 : z 2 = 0 ∨ z 2 = 1 := by
    have := hz.1 2
    omega
  rcases h0 with h0 | h0 <;>
    rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;>
    simp_all [Fin.sum_univ_succ]

def patternMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0;
     1, 0, 1;
     0, 1, 1]

theorem pattern_determinant :
    Matrix.det patternMatrix = -2 := by
  decide

/-- **H28 exact refutation of universal pattern-row integrality.** -/
theorem pure_pattern_matrix_claim_is_false :
    TrianglePolytope half ∧
    (∑ i, half i) = 3 / 2 ∧
    (∀ z : Fin 3 → ℤ,
      ((∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
       z 0 + z 1 ≤ 1 ∧ z 0 + z 2 ≤ 1 ∧ z 1 + z 2 ≤ 1) →
      (∑ i, z i) ≤ 1) ∧
    Matrix.det patternMatrix = -2 :=
  ⟨half_is_feasible.1, half_is_feasible.2,
    integer_objective_le_one, pattern_determinant⟩

end H28

end

end Msverify.K3.Historical.Counterexamples
