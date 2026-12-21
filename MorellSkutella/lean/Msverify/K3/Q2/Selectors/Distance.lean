/-
Literal data for Distance. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Selectors.Distance

abbrev Vertex := Fin 7
abbrev Arc := Fin 14

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,2), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5),
   (2,3), (2,4), (2,5), (2,6), (3,4), (5,6)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[1],
    [0,4]],
   [[0,5],
    [1,8],
    [0,4,8]],
   [[0,6],
    [1,9],
    [0,4,9],
    [0,5,12],
    [1,8,12],
    [0,4,8,12]],
   [[2],
    [0,7],
    [1,10],
    [0,4,10]],
   [[3],
    [1,11],
    [0,4,11],
    [2,13],
    [0,7,13],
    [1,10,13],
    [0,4,10,13]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![4,5,6]
  d := ![9,8,5]
  D := 1296
  u := ![![584,712,0,0,464,8,112,0,8,1168,0,0,16,0],
      ![90,0,1206,0,9,0,0,81,0,0,9,0,0,0],
      ![864,0,0,432,432,0,0,432,0,0,0,432,0,432]]
  rules := ⟨[1,3,4,5,6,7,8,10,11,12,13], [0,2], [0],
    ![1,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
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
      (6, 4, 7) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 168 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Selectors.Distance
