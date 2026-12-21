/-
The archived half-cap diagnostic and a pair of exact ordinary unit-cap
dual witnesses on the two-by-two abstract crossing. In both systems
every feasible red marginal is pinned to one half on the tested arc.
-/
import Msverify.K3.Q2.Controls.ArcDual

namespace Msverify.K3.Q2.Controls.ArcDual

open Crossing JointFractional

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Diagnostic

abbrev Vertex := Fin 5
abbrev Arc := Fin 5

def tail : Arc → Vertex := ![0,0,0,0,1]
def head : Arc → Vertex := ![1,2,3,4,4]
def dest : Fin 3 → Vertex := ![2,3,4]
def rules : Rules Arc := ⟨[0,3,4], [], [], fun _ => 0⟩
def tab : Vertex → List (List Arc) := ![[[]], [[0]], [[1]], [[2]], [[3],[0,4]]]

def paths : Fin 3 → Mixture Arc := ![[(2,[1])],[(2,[2])],[(1,[3]),(1,[0,4])]]

theorem graph : IsRankedDAG tail head ∧ (∀ i, dest i ≠ 0) ∧ Function.Injective dest := by
  refine ⟨⟨Fin.val, by decide +kernel⟩, by decide +kernel, ?_⟩
  exact fun _ _ => (show ∀ i j, dest i = dest j → i = j by decide +kernel) _ _

theorem table : Table tail head 0 dest tab := by constructor <;> decide +kernel

theorem witness : Witness tab dest rules 2 paths := by constructor <;> decide +kernel

noncomputable def y := point 2 paths

theorem primal : Pair tail head 0 dest rules (1/2) (fun a => y 0 a + y 1 a) (y 2) := by
  have hp := combine (witness.feasible table)
  refine ⟨hp.blue, hp.red, hp.blueDiv, hp.redDiv, hp.lower, fun a ha => ?_, hp.mid⟩
  unfold y
  rw [point_total, (show ∀ a ∈ rules.thin, total paths a = 1 by decide +kernel) a ha]
  norm_num

theorem ordinary : ∃ p, PathFeasible tail head 0 dest rules.T rules.M rules.lower p := by
  let l : Triple Arc := ([1],[2],[3])
  have hm : l ∈ routes tab dest := by decide +kernel
  obtain ⟨p,hp⟩ := table.decode hm
  have hc : rules.Covers := by unfold Rules.Covers; decide +kernel
  exact ⟨p, (Rules.good_iff hc p).mp (by rw [hp]; decide +kernel)⟩

def plus : Cert Vertex Arc where
  φ := fun _ => 0
  ψ := ![-2,-2,-2,-2,0]
  μ := fun _ => 0
  τ := ![0,0,0,0,2]
  β := fun _ => 0
  κ := 2

def minus : Cert Vertex Arc where
  φ := fun _ => 0
  ψ := fun _ => 0
  μ := fun _ => 0
  τ := ![0,0,0,2,0]
  β := fun _ => 0
  κ := -2

theorem certificate : Half tail head 0 dest rules (1/2) 3 plus minus := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem forced {g r : Arc → ℝ} (p : Pair tail head 0 dest rules (1/2) g r) :
    r 3 = 1/2 ∧ ∀ N : Arc → ℤ, r ≠ fun a => (N a : ℝ) :=
  ⟨certificate.forced p, certificate.no_integer p⟩

end Diagnostic

namespace CrossingUnit

open Crossing.Small

theorem abstract_rows :
    LastAnchor.Rows rules.T rules.M rules.lower 1 ∧ LastAnchor.Rows rules.T rules.M rules.lower 2 := by
  refine ⟨rows,?_⟩
  apply rows_of_bounds (r := rules) <;> decide +kernel

def plus : Cert Vertex Arc where
  φ := ![0,0,2,2,0,0,0,0,0,1,0,0,0,1,1,0]
  ψ := ![0,0,0,0,0,-2,0,0,-2,-1,0,0,-1,0,-1,0]
  μ := fun a => if a = 6 then 2 else 0
  τ := fun a => if a = 10 ∨ a = 12 then 1 else 0
  β := fun a => if a = 1 then 2 else 0
  κ := 2

def minus : Cert Vertex Arc where
  φ := ![0,0,2,2,0,2,0,2,2,2,0,1,1,2,2,0]
  ψ := ![0,0,0,0,0,0,-2,0,0,0,0,1,0,1,0,1]
  μ := fun _ => 0
  τ := fun a => if a = 9 then 2 else if a = 11 ∨ a = 12 then 1 else 0
  β := fun a => if a = 1 then 2 else 0
  κ := -2

theorem certificate : Half tail head 0 dest rules 1 7 plus minus := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · decide +kernel
  · decide +kernel

theorem primal :
    ∃ g r, Pair tail head 0 dest rules 1 g r ∧ (∀ a, 0 < g a + r a) ∧ r 7 = 1/2 :=
  ⟨_,_,combine feasible,witness.positive_total,certificate.forced (combine feasible)⟩

/-- The two endpoint exclusions strengthen path infeasibility to a
projection singleton for the relaxed real problem. -/
theorem forced {g r : Arc → ℝ} (p : Pair tail head 0 dest rules 1 g r) :
    r 7 = 1/2 ∧ ∀ N : Arc → ℤ, r ≠ fun a => (N a : ℝ) :=
  ⟨certificate.forced p, certificate.no_integer p⟩

theorem labelled {y : Fin 3 → Arc → ℝ}
    (h : Feasible tail head 0 dest rules.T rules.M rules.lower y) :
    y 2 7 = 1/2 :=
  certificate.forced (combine h)

theorem no_paths : ¬ ∃ p, PathFeasible tail head 0 dest rules.T rules.M rules.lower p :=
  certificate.no_paths

end CrossingUnit

end Msverify.K3.Q2.Controls.ArcDual
