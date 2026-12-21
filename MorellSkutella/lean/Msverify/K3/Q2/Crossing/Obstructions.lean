/-
Three finite witnesses against abstract projection. Each proof uses
the original graph's entire routing type, including switches.
-/
import Msverify.K3.Q2.Crossing.Mixtures
import Msverify.K3.Q2.Crossing.Small
import Msverify.K3.Q2.Crossing.Wide
import Msverify.K3.Q2.Crossing.Origin

namespace Msverify.K3.Q2.Crossing

open JointFractional LastAnchor

section

variable {V A : Type*} [DecidableEq A] {tail head : A → V} {s : V} {t : Fin 3 → V}
  {tab : V → List (List A)} {r : Rules A}

def avoiding (ls : List (List A)) (m : A) := ls.filter (fun l => decide (m ∉ l))

def usingArc (ls : List (List A)) (g : A) := ls.filter (fun l => decide (g ∈ l))

/-- The first blue uses the unique mid arc and leaves one unit of lower
deficit at the gate. Blue two cannot reach the gate while avoiding mid.
After forcing the red gate all remaining choices intersect. -/
structure Grid (r : Rules A) (tab : V → List (List A)) (t : Fin 3 → V)
    (m g : A) (n : ℕ) : Prop where
  mid : r.mid = [m]
  first : ∀ p ∈ tab (t 0), m ∈ p ∧ bit p g + 1 = r.lower g
  second : ∀ q ∈ tab (t 1), m ∉ q → g ∉ q
  blues : (avoiding (tab (t 1)) m).length = n
  reds : (usingArc (tab (t 2)) g).length = n
  hit : ∀ q ∈ avoiding (tab (t 1)) m, ∀ w ∈ usingArc (tab (t 2)) g,
    ∃ e ∈ r.thin, e ∈ q ∧ e ∈ w

/-- Exclusion by the forced origins and cell intersections, independently
of the complete rejection counts. -/
theorem Grid.exclude {m g : A} {n : ℕ} (h : Grid r tab t m g n)
    (ht : Table tail head s t tab) :
    ¬ ∃ P, PathFeasible tail head s t r.T r.M r.lower P := by
  rintro ⟨P, hp⟩
  obtain ⟨hm, hg⟩ := h.first _ (ht.complete (P 0))
  have h1 : (P 0).flow m = 1 := ((P 0).flow_eq_one_iff_mem m).mpr hm
  have hb : m ∉ (P 1).arcs := by
    intro hq
    have h2 := ((P 1).flow_eq_one_iff_mem m).mpr hq
    have := hp.mid m (by simp [Rules.M, h.mid])
    omega
  have hbg := ((P 1).flow_eq_zero_iff_not_mem g).mpr (h.second _ (ht.complete (P 1)) hb)
  rw [bit_eq] at hg
  have hrg : g ∈ (P 2).arcs := by
    by_contra hh
    have := ((P 2).flow_eq_zero_iff_not_mem g).mpr hh
    have := hp.lower g
    omega
  obtain ⟨e, he, hq, hw⟩ := h.hit _ (List.mem_filter.mpr
    ⟨ht.complete (P 1), decide_eq_true hb⟩) _ (List.mem_filter.mpr
    ⟨ht.complete (P 2), decide_eq_true hrg⟩)
  have := ((P 1).flow_eq_one_iff_mem e).mpr hq
  have := ((P 2).flow_eq_one_iff_mem e).mpr hw
  have := (P 0).flow_nonneg e
  have := hp.thin e he
  omega

/-- The positive lower, mid row and common thin-cell value are prescribed
without numerical tolerance. All edges receive positive aggregate mass. -/
structure Loads (r : Rules A) (m g : A) (z : ℝ) (y : Fin 3 → A → ℝ) : Prop where
  firstIntegral : ∀ a, y 0 a = 0 ∨ y 0 a = 1
  mid : y 0 m = 1 ∧ y 1 m = 0
  gate : y 0 g + y 1 g + y 2 g = (r.lower g : ℝ)
  cells : ∀ e, r.T e → y 0 e + y 1 e + y 2 e = z
  support : ∀ e, 0 < y 0 e + y 1 e + y 2 e

omit [DecidableEq A] in
theorem rows_of_bounds {j : ℤ} (hdis : ∀ a ∈ r.thin, a ∉ r.mid)
    (hb : ∀ a, 0 ≤ r.lower a ∧ r.lower a ≤ j)
    (ht : ∀ a ∈ r.thin, r.lower a = 0)
    (hm : ∀ a ∈ r.mid, r.lower a ≤ 1) :
    Rows r.T r.M r.lower j :=
  ⟨hdis, hb, ht, hm⟩

theorem Witness.loads {D : ℕ} {w : Fin 3 → Mixture A} {m g : A}
    (hw : Witness tab t r D w)
    (h0 : ∀ a, mass (w 0) a = 0 ∨ mass (w 0) a = (D : ℤ))
    (hm : mass (w 0) m = (D : ℤ) ∧ mass (w 1) m = 0)
    (hg : total w g = r.lower g * (D : ℤ))
    (ht : ∀ e ∈ r.thin, total w e = 2) :
    Loads r m g (2 / (D : ℝ)) (point D w) := by
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hw.positive.ne'
  refine ⟨?_, ?_, ?_, ?_, hw.positive_total⟩
  · intro a
    rcases h0 a with h | h <;> simp [point, scaled, h, hd]
  · simp [point, scaled, hm, hd]
  · rw [point_total, hg]
    push_cast
    rw [mul_div_cancel_right₀ _ hd]
  · intro e he
    rw [point_total, ht e he]
    norm_num

end

namespace Small

theorem rows : Rows rules.T rules.M rules.lower 1 := by
  apply rows_of_bounds (r := rules) <;> decide +kernel

theorem only_gate : rules.lower 6 = 1 ∧ ∀ a, a ≠ 6 → rules.lower a = 0 := by
  decide +kernel

theorem witness : Witness tab dest rules 2 paths := by
  constructor <;> decide +kernel

theorem loads : Loads rules 1 6 (2 / 2) (point 2 paths) := by
  apply witness.loads <;> decide +kernel

theorem feasible : Feasible tail head 0 dest rules.T rules.M rules.lower (point 2 paths) :=
  witness.feasible table

theorem grid : Grid rules tab dest 1 6 4 := by
  constructor <;> decide +kernel

theorem no_solution : ¬ ∃ P, PathFeasible tail head 0 dest rules.T rules.M rules.lower P :=
  grid.exclude table

theorem refutes : ¬ E.{0,0} 1 := fun h =>
  no_solution (h tail head 0 dest _ _ _ dag ne_source distinct rows _ feasible)

end Small

namespace Wide

theorem rows : Rows rules.T rules.M rules.lower 1 := by
  apply rows_of_bounds (r := rules) <;> decide +kernel

theorem only_gate : rules.lower 4 = 1 ∧ ∀ a, a ≠ 4 → rules.lower a = 0 := by
  decide +kernel

theorem witness : Witness tab dest rules 3 paths := by
  constructor <;> decide +kernel

theorem loads : Loads rules 1 4 (2 / 3) (point 3 paths) := by
  apply witness.loads <;> decide +kernel

theorem feasible : Feasible tail head 0 dest rules.T rules.M rules.lower (point 3 paths) :=
  witness.feasible table

theorem grid : Grid rules tab dest 1 4 15 := by
  constructor <;> decide +kernel

theorem no_solution : ¬ ∃ P, PathFeasible tail head 0 dest rules.T rules.M rules.lower P :=
  grid.exclude table

theorem refutes : ¬ E.{0,0} 1 := fun h =>
  no_solution (h tail head 0 dest _ _ _ dag ne_source distinct rows _ feasible)

end Wide

namespace Origin

theorem rows : Rows rules.T rules.M rules.lower 2 := by
  apply rows_of_bounds (r := rules) <;> decide +kernel

theorem only_gate : rules.lower 0 = 2 ∧ ∀ a, a ≠ 0 → rules.lower a = 0 := by
  decide +kernel

theorem witness : Witness tab dest rules 2 paths := by
  constructor <;> decide +kernel

theorem loads : Loads rules 1 0 (2 / 2) (point 2 paths) := by
  apply witness.loads <;> decide +kernel

theorem feasible : Feasible tail head 0 dest rules.T rules.M rules.lower (point 2 paths) :=
  witness.feasible table

theorem grid : Grid rules tab dest 1 0 4 := by
  constructor <;> decide +kernel

theorem no_solution : ¬ ∃ P, PathFeasible tail head 0 dest rules.T rules.M rules.lower P :=
  grid.exclude table

theorem refutes : ¬ E.{0,0} 2 := fun h =>
  no_solution (h tail head 0 dest _ _ _ dag ne_source distinct rows _ feasible)

end Origin

theorem refutes_three : ¬ E.{0,0} 3 :=
  fun h => Origin.refutes (three_iff_two.mp h)

/-- This point meets every thin cap strictly, but its mid and gate rows are tight. -/
theorem Wide.strict_thin :
    ∀ a, Wide.rules.T a →
      point 3 Wide.paths 0 a + point 3 Wide.paths 1 a + point 3 Wide.paths 2 a < 1 := by
  intro a ha
  rw [Wide.loads.cells a ha]
  norm_num

namespace Origin

/-- The original stronger control also required the second source arc. -/
def secondary : Rules Arc :=
  { rules with active := [0, 3], lower := fun e => if e = 3 then 1 else rules.lower e }

theorem secondary_rows : Rows secondary.T secondary.M secondary.lower 2 := by
  apply rows_of_bounds (r := secondary) <;> decide +kernel

theorem secondary_witness : Witness tab dest secondary 2 paths := by
  constructor <;> decide +kernel

theorem secondary_feasible :
    Feasible tail head 0 dest secondary.T secondary.M secondary.lower (point 2 paths) :=
  secondary_witness.feasible table

theorem secondary_counts : census secondary (routes tab dest) =
    ⟨40, 25, 16, 0, 3, 9, 16⟩ := by decide +kernel

theorem secondary_no_solution :
    ¬ ∃ P, PathFeasible tail head 0 dest secondary.T secondary.M secondary.lower P := by
  apply table.no_solution (r := secondary)
  · unfold Rules.Covers
    decide +kernel
  · rw [secondary_counts]

end Origin

end Msverify.K3.Q2.Crossing
