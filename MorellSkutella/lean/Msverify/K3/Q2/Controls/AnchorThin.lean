/-
Literal data for AnchorThin. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.AnchorThin

open Selectors

abbrev Vertex := Fin 6
abbrev Arc := Fin 9

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (2,3),
   (2,5)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[0,4]],
   [[1],
    [0,5],
    [0,4,7]],
   [[2],
    [0,6]],
   [[3],
    [0,4,8]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![3,4,5]
  d := ![9,8,5]
  D := 720
  u := ![![680,40,0,0,32,648,0,32,0],
      ![675,0,45,0,0,0,675,0,0],
      ![648,0,0,72,648,0,0,0,648]]
  rules := ⟨[1,2,3,4,7,8], [6], [0],
    ![3,0,0,0,0,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8]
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
      (3, 2, 2) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 12 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.AnchorThin
