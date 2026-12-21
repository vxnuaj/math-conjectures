/-
Literal data for Saturation. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.Saturation

open Selectors

abbrev Vertex := Fin 7
abbrev Arc := Fin 10

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,2), (1,2), (1,4), (1,5), (1,6), (2,3), (3,4),
   (3,5), (3,6)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[1],
    [0,2]],
   [[1,6],
    [0,2,6]],
   [[0,3],
    [1,6,7],
    [0,2,6,7]],
   [[0,4],
    [1,6,8],
    [0,2,6,8]],
   [[0,5],
    [1,6,9],
    [0,2,6,9]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![4,5,6]
  d := ![9,8,5]
  D := 100
  u := ![![65,35,30,35,0,0,65,65,0,0],
      ![50,50,0,0,50,0,50,0,50,0],
      ![84,16,68,0,0,16,84,0,0,84]]
  rules := ⟨[3,4,5,8,9], [1,2,7], [0,1,6],
    ![2,1,0,0,0,0,2,0,0,0]⟩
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
      (3, 3, 3) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 27 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.Saturation
