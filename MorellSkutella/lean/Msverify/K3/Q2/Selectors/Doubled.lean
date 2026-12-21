/-
Literal data for Doubled. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Selectors.Doubled

abbrev Vertex := Fin 7
abbrev Arc := Fin 15

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,3), (0,5), (0,6), (1,2), (1,3), (1,4), (2,3),
   (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (5,6)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[0,4]],
   [[1],
    [0,5],
    [0,4,7]],
   [[0,6],
    [1,10],
    [0,5,10],
    [0,4,7,10]],
   [[2],
    [0,4,8],
    [1,11],
    [0,5,11],
    [0,4,7,11],
    [0,6,13],
    [1,10,13],
    [0,5,10,13],
    [0,4,7,10,13]],
   [[3],
    [0,4,9],
    [1,12],
    [0,5,12],
    [0,4,7,12],
    [2,14],
    [0,4,8,14],
    [1,11,14],
    [0,5,11,14],
    [0,4,7,11,14],
    [0,6,13,14],
    [1,10,13,14],
    [0,5,10,13,14],
    [0,4,7,10,13,14]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![4,5,6]
  d := ![9,8,5]
  D := 76320
  u := ![![76320,0,0,0,11085,39195,26040,11085,0,0,50280,0,0,0,0],
      ![60340,0,15980,0,60340,0,0,31945,28395,0,31720,225,0,31720,0],
      ![56456,15264,0,4600,5255,51201,0,4895,0,360,71000,0,360,71000,71000]]
  rules := ⟨[1,2,3,6,7,8,9,11,12,14], [4,5,13], [0,4,5,10,13],
    ![3,0,0,0,1,1,0,0,0,0,2,0,0,1,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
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
      (4, 9, 14) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 504 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Selectors.Doubled
