/-
Literal data for AnchorLower. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.AnchorLower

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
  D := 216000
  u := ![![204000,12000,133960,70040,0,0,145960,145960,0,0],
      ![202500,13500,132975,0,69525,0,146475,0,146475,0],
      ![194400,21600,127656,0,0,66744,149256,0,0,149256]]
  rules := ⟨[1,3,4,5,9], [7,8], [0,2,6],
    ![3,0,1,0,0,0,2,0,0,0]⟩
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

end Msverify.K3.Q2.Controls.AnchorLower
