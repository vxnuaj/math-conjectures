/-
Side crossing graph. Arc indices start at zero in the displayed order.
The prefix lists are checked below against every graph arc.
-/
import Msverify.K3.Q2.Crossing.Enumeration

namespace Msverify.K3.Q2.Crossing.Side

abbrev Vertex := Fin 15
abbrev Arc := Fin 21

def arcs : List (Vertex × Vertex) :=
  [(0,1), (1,2), (2,3), (0,4), (4,5), (4,9), (2,5), (2,7),
   (5,6), (7,8), (9,10), (11,12), (6,7), (6,9), (8,11), (10,11),
   (8,13), (12,13), (10,14), (12,14), (1,3)]

def tail (a : Arc) : Vertex := (arcs.get a).1

def head (a : Arc) : Vertex := (arcs.get a).2

def dest : Fin 3 → Vertex := ![3,13,14]

def rules : Rules Arc :=
  ⟨[2,4,5,6,7,12,13,14,15,16,17,18,19], [1,3,8,9,10,11], [0,1], fun e => if e = 0 then 2 else if e = 1 then 1 else 0⟩

/-- Positive masses in units of 1/2, followed by the corresponding arc lists. -/
def paths : Fin 3 → List (ℕ × List Arc) :=
  ![[(16,[0,20]), (2,[0,1,2])],
    [(7,[3,4,8,12,9,16]), (7,[3,5,10,15,11,17]), (1,[0,1,7,9,16]), (1,[0,1,6,8,13,10,15,11,17])],
    [(5,[0,1,6,8,13,10,18]), (5,[0,1,7,9,14,11,19])]]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[0,1]],
   [[0,1,2],
    [0,20]],
   [[3]],
   [[3,4],
    [0,1,6]],
   [[3,4,8],
    [0,1,6,8]],
   [[0,1,7],
    [3,4,8,12],
    [0,1,6,8,12]],
   [[0,1,7,9],
    [3,4,8,12,9],
    [0,1,6,8,12,9]],
   [[3,5],
    [3,4,8,13],
    [0,1,6,8,13]],
   [[3,5,10],
    [3,4,8,13,10],
    [0,1,6,8,13,10]],
   [[0,1,7,9,14],
    [3,4,8,12,9,14],
    [0,1,6,8,12,9,14],
    [3,5,10,15],
    [3,4,8,13,10,15],
    [0,1,6,8,13,10,15]],
   [[0,1,7,9,14,11],
    [3,4,8,12,9,14,11],
    [0,1,6,8,12,9,14,11],
    [3,5,10,15,11],
    [3,4,8,13,10,15,11],
    [0,1,6,8,13,10,15,11]],
   [[0,1,7,9,16],
    [3,4,8,12,9,16],
    [0,1,6,8,12,9,16],
    [0,1,7,9,14,11,17],
    [3,4,8,12,9,14,11,17],
    [0,1,6,8,12,9,14,11,17],
    [3,5,10,15,11,17],
    [3,4,8,13,10,15,11,17],
    [0,1,6,8,13,10,15,11,17]],
   [[3,5,10,18],
    [3,4,8,13,10,18],
    [0,1,6,8,13,10,18],
    [0,1,7,9,14,11,19],
    [3,4,8,12,9,14,11,19],
    [0,1,6,8,12,9,14,11,19],
    [3,5,10,15,11,19],
    [3,4,8,13,10,15,11,19],
    [0,1,6,8,13,10,15,11,19]]]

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
      (2, 9, 9) ∧ (routes tab dest).length = 162 := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem counts : census rules (routes tab dest) =
    ⟨40, 45, 31, 46, 60, 72, 77⟩ := by decide +kernel

end Msverify.K3.Q2.Crossing.Side
