/-
Literal data for Tie. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Selectors.Tie

abbrev Vertex := Fin 5
abbrev Arc := Fin 5

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,2), (1,3), (1,4), (2,3)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[1]],
   [[0,2],
    [1,4]],
   [[0,3]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![2,3,4]
  d := ![5,4,3]
  D := 8
  u := ![![0,8,0,0,0],
      ![1,7,1,0,7],
      ![8,0,0,8,0]]
  rules := ⟨[2], [0,3,4], [0,1],
    ![1,2,0,0,0]⟩
  arcs := [0,1,2,3,4]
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
      (1, 2, 1) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 2 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Selectors.Tie
