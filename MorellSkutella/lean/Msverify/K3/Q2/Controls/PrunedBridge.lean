/-
Literal data for PrunedBridge. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.PrunedBridge

open Selectors

abbrev Vertex := Fin 16
abbrev Arc := Fin 19

def edges : List (Vertex × Vertex) :=
  [(1,2), (3,4), (5,6), (7,8), (9,10), (11,12), (0,1), (2,3),
   (4,5), (6,7), (8,9), (10,11), (12,13), (4,7), (8,11), (12,14),
   (2,5), (6,9), (12,15)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[6]],
   [[6,0]],
   [[6,0,7]],
   [[6,0,7,1]],
   [[6,0,7,1,8],
    [6,0,16]],
   [[6,0,7,1,8,2],
    [6,0,16,2]],
   [[6,0,7,1,8,2,9],
    [6,0,16,2,9],
    [6,0,7,1,13]],
   [[6,0,7,1,8,2,9,3],
    [6,0,16,2,9,3],
    [6,0,7,1,13,3]],
   [[6,0,7,1,8,2,9,3,10],
    [6,0,16,2,9,3,10],
    [6,0,7,1,13,3,10],
    [6,0,7,1,8,2,17],
    [6,0,16,2,17]],
   [[6,0,7,1,8,2,9,3,10,4],
    [6,0,16,2,9,3,10,4],
    [6,0,7,1,13,3,10,4],
    [6,0,7,1,8,2,17,4],
    [6,0,16,2,17,4]],
   [[6,0,7,1,8,2,9,3,10,4,11],
    [6,0,16,2,9,3,10,4,11],
    [6,0,7,1,13,3,10,4,11],
    [6,0,7,1,8,2,17,4,11],
    [6,0,16,2,17,4,11],
    [6,0,7,1,8,2,9,3,14],
    [6,0,16,2,9,3,14],
    [6,0,7,1,13,3,14]],
   [[6,0,7,1,8,2,9,3,10,4,11,5],
    [6,0,16,2,9,3,10,4,11,5],
    [6,0,7,1,13,3,10,4,11,5],
    [6,0,7,1,8,2,17,4,11,5],
    [6,0,16,2,17,4,11,5],
    [6,0,7,1,8,2,9,3,14,5],
    [6,0,16,2,9,3,14,5],
    [6,0,7,1,13,3,14,5]],
   [[6,0,7,1,8,2,9,3,10,4,11,5,12],
    [6,0,16,2,9,3,10,4,11,5,12],
    [6,0,7,1,13,3,10,4,11,5,12],
    [6,0,7,1,8,2,17,4,11,5,12],
    [6,0,16,2,17,4,11,5,12],
    [6,0,7,1,8,2,9,3,14,5,12],
    [6,0,16,2,9,3,14,5,12],
    [6,0,7,1,13,3,14,5,12]],
   [[6,0,7,1,8,2,9,3,10,4,11,5,15],
    [6,0,16,2,9,3,10,4,11,5,15],
    [6,0,7,1,13,3,10,4,11,5,15],
    [6,0,7,1,8,2,17,4,11,5,15],
    [6,0,16,2,17,4,11,5,15],
    [6,0,7,1,8,2,9,3,14,5,15],
    [6,0,16,2,9,3,14,5,15],
    [6,0,7,1,13,3,14,5,15]],
   [[6,0,7,1,8,2,9,3,10,4,11,5,18],
    [6,0,16,2,9,3,10,4,11,5,18],
    [6,0,7,1,13,3,10,4,11,5,18],
    [6,0,7,1,8,2,17,4,11,5,18],
    [6,0,16,2,17,4,11,5,18],
    [6,0,7,1,8,2,9,3,14,5,18],
    [6,0,16,2,9,3,14,5,18],
    [6,0,7,1,13,3,14,5,18]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![13,14,15]
  d := ![13,11,7]
  D := 462
  u := ![![462,0,462,462,0,462,462,0,0,462,0,0,462,0,462,0,462,0,0],
      ![462,0,462,462,147,462,462,0,0,462,147,147,0,0,315,462,462,0,0],
      ![462,253,220,242,220,462,462,253,11,0,0,220,0,242,242,0,209,220,462]]
  rules := ⟨[1,4,7,8,10,11,13,17], [18], [0,2,3,5,6,9,14,16],
    ![3,0,3,3,0,3,3,0,0,2,0,0,0,0,2,0,3,0,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
  tab v := prefixes.get v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem sound : sample.Sound := by
  constructor
  · exact ⟨Fin.val, by decide +kernel⟩
  all_goals first | decide +kernel | constructor <;> decide +kernel

theorem path_counts :
    (Nat.card (DirectedPath sample.tail sample.head sample.s (sample.t 0)),
     Nat.card (DirectedPath sample.tail sample.head sample.s (sample.t 1)),
     Nat.card (DirectedPath sample.tail sample.head sample.s (sample.t 2))) =
      (8, 8, 8) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 512 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.PrunedBridge
