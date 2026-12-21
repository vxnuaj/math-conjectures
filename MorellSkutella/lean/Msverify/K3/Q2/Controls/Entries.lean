/-
Literal data for Entries. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.Entries

open Selectors

abbrev Vertex := Fin 6
abbrev Arc := Fin 10

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,2), (0,3), (0,4), (1,4), (1,5), (2,3), (2,4),
   (3,4), (4,5)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[1]],
   [[2],
    [1,6]],
   [[3],
    [0,4],
    [1,7],
    [2,8],
    [1,6,8]],
   [[0,5],
    [3,9],
    [0,4,9],
    [1,7,9],
    [2,8,9],
    [1,6,8,9]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![1,4,5]
  d := ![5,4,3]
  D := 456
  u := ![![456,0,0,0,0,0,0,0,0,0],
      ![228,179,46,3,228,0,114,65,160,0],
      ![156,300,0,0,0,156,300,0,300,300]]
  rules := ⟨[2,3,4,5,6,7,9], [1,8], [0,1,8],
    ![2,1,0,0,0,0,0,0,1,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9]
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
      (1, 5, 6) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 30 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.Entries
