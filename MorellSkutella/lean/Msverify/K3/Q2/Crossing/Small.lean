/-
Small crossing graph. Arc indices start at zero in the displayed order.
The prefix lists are checked below against every graph arc.
-/
import Msverify.K3.Q2.Crossing.Enumeration

namespace Msverify.K3.Q2.Crossing.Small

abbrev Vertex := Fin 16
abbrev Arc := Fin 21

def arcs : List (Vertex × Vertex) :=
  [(0,1), (1,2), (2,3), (0,4), (4,6), (4,10), (2,5), (5,6),
   (5,8), (6,7), (8,9), (10,11), (12,13), (7,8), (7,10), (9,12),
   (11,12), (9,14), (13,14), (11,15), (13,15)]

def tail (a : Arc) : Vertex := (arcs.get a).1

def head (a : Arc) : Vertex := (arcs.get a).2

def dest : Fin 3 → Vertex := ![3,14,15]

def rules : Rules Arc :=
  ⟨[9,10,11,12], [1], [6], fun e => if e = 6 then 1 else 0⟩

/-- Positive masses in units of 1/2, followed by the corresponding arc lists. -/
def paths : Fin 3 → List (ℕ × List Arc) :=
  ![[(2,[0,1,2])],
    [(1,[3,4,9,13,10,17]), (1,[3,5,11,16,12,18])],
    [(1,[0,1,6,7,9,14,11,19]), (1,[0,1,6,8,10,15,12,20])]]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[0,1]],
   [[0,1,2]],
   [[3]],
   [[0,1,6]],
   [[3,4],
    [0,1,6,7]],
   [[3,4,9],
    [0,1,6,7,9]],
   [[0,1,6,8],
    [3,4,9,13],
    [0,1,6,7,9,13]],
   [[0,1,6,8,10],
    [3,4,9,13,10],
    [0,1,6,7,9,13,10]],
   [[3,5],
    [3,4,9,14],
    [0,1,6,7,9,14]],
   [[3,5,11],
    [3,4,9,14,11],
    [0,1,6,7,9,14,11]],
   [[0,1,6,8,10,15],
    [3,4,9,13,10,15],
    [0,1,6,7,9,13,10,15],
    [3,5,11,16],
    [3,4,9,14,11,16],
    [0,1,6,7,9,14,11,16]],
   [[0,1,6,8,10,15,12],
    [3,4,9,13,10,15,12],
    [0,1,6,7,9,13,10,15,12],
    [3,5,11,16,12],
    [3,4,9,14,11,16,12],
    [0,1,6,7,9,14,11,16,12]],
   [[0,1,6,8,10,17],
    [3,4,9,13,10,17],
    [0,1,6,7,9,13,10,17],
    [0,1,6,8,10,15,12,18],
    [3,4,9,13,10,15,12,18],
    [0,1,6,7,9,13,10,15,12,18],
    [3,5,11,16,12,18],
    [3,4,9,14,11,16,12,18],
    [0,1,6,7,9,14,11,16,12,18]],
   [[3,5,11,19],
    [3,4,9,14,11,19],
    [0,1,6,7,9,14,11,19],
    [0,1,6,8,10,15,12,20],
    [3,4,9,13,10,15,12,20],
    [0,1,6,7,9,13,10,15,12,20],
    [3,5,11,16,12,20],
    [3,4,9,14,11,16,12,20],
    [0,1,6,7,9,14,11,16,12,20]]]

def tab (v : Vertex) : List (List Arc) := prefixes.get v

theorem dag : IsRankedDAG tail head := by
  exact ⟨Fin.val, by decide +kernel⟩

theorem ne_source : ∀ i, dest i ≠ 0 := by decide +kernel

theorem distinct : Function.Injective dest := by
  unfold Function.Injective
  decide +kernel

theorem covers : rules.Covers := by
  unfold Rules.Covers
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem table : Table tail head 0 dest tab := by
  constructor <;> decide +kernel

theorem sizes :
    ((tab (dest 0)).length, (tab (dest 1)).length, (tab (dest 2)).length) =
      (1, 9, 9) ∧ (routes tab dest).length = 81 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem counts : census rules (routes tab dest) =
    ⟨20, 45, 16, 0, 3, 12, 16⟩ := by decide +kernel

end Msverify.K3.Q2.Crossing.Small
