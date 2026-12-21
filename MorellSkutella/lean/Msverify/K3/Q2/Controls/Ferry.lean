/-
Literal data for Ferry. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.Ferry

open Selectors

abbrev Vertex := Fin 14
abbrev Arc := Fin 24

def edges : List (Vertex × Vertex) :=
  [(1,3), (3,4), (4,5), (5,6), (6,7), (7,8), (8,9), (9,11),
   (0,1), (0,2), (0,12), (2,13), (3,5), (3,7), (3,9), (9,10),
   (4,12), (4,13), (6,12), (6,13), (8,12), (8,13), (11,12), (11,13)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[8]],
   [[9]],
   [[8,0]],
   [[8,0,1]],
   [[8,0,1,2],
    [8,0,12]],
   [[8,0,1,2,3],
    [8,0,12,3]],
   [[8,0,1,2,3,4],
    [8,0,12,3,4],
    [8,0,13]],
   [[8,0,1,2,3,4,5],
    [8,0,12,3,4,5],
    [8,0,13,5]],
   [[8,0,1,2,3,4,5,6],
    [8,0,12,3,4,5,6],
    [8,0,13,5,6],
    [8,0,14]],
   [[8,0,1,2,3,4,5,6,15],
    [8,0,12,3,4,5,6,15],
    [8,0,13,5,6,15],
    [8,0,14,15]],
   [[8,0,1,2,3,4,5,6,7],
    [8,0,12,3,4,5,6,7],
    [8,0,13,5,6,7],
    [8,0,14,7]],
   [[10],
    [8,0,1,16],
    [8,0,1,2,3,18],
    [8,0,12,3,18],
    [8,0,1,2,3,4,5,20],
    [8,0,12,3,4,5,20],
    [8,0,13,5,20],
    [8,0,1,2,3,4,5,6,7,22],
    [8,0,12,3,4,5,6,7,22],
    [8,0,13,5,6,7,22],
    [8,0,14,7,22]],
   [[9,11],
    [8,0,1,17],
    [8,0,1,2,3,19],
    [8,0,12,3,19],
    [8,0,1,2,3,4,5,21],
    [8,0,12,3,4,5,21],
    [8,0,13,5,21],
    [8,0,1,2,3,4,5,6,7,23],
    [8,0,12,3,4,5,6,7,23],
    [8,0,13,5,6,7,23],
    [8,0,14,7,23]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![12,13,10]
  d := ![9,8,5]
  D := 576
  u := ![![512,128,0,128,0,128,0,128,512,0,64,0,128,128,128,0,128,0,128,0,128,0,128,0],
      ![468,63,36,63,36,63,36,387,468,108,0,108,27,27,351,0,0,27,0,27,0,27,0,387],
      ![576,576,576,576,576,576,576,0,576,0,0,0,0,0,0,576,0,0,0,0,0,0,0,0]]
  rules := ⟨[9,10,11,12,13,16,17,18,19,20,21,22], [1,2,3,4,5,6,7,14,15,23], [0,1,2,3,4,5,6,8],
    ![3,1,1,1,1,1,1,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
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
      (11, 11, 4) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 484 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.Ferry
