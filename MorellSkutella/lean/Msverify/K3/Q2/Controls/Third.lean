/-
Literal data for Third. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Controls.Third

open Selectors

abbrev Vertex := Fin 5
abbrev Arc := Fin 7

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,3), (1,2), (1,3), (1,4), (2,3), (3,4)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[0,2]],
   [[1],
    [0,3],
    [0,2,5]],
   [[0,4],
    [1,6],
    [0,3,6],
    [0,2,5,6]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![1,2,4]
  d := ![13,10,7]
  D := 21553137385106566650953
  u := ![![21553137385106566650953,0,0,0,0,0,0],
      ![21553137385106566650953,0,21553137385106566650953,0,0,0,0],
      ![14542952866471531766329,7010184518635034884624,2891689752440637642052,9664988443905939478620,1986274670124954645657,2891689752440637642052,19566862714981612005296]]
  rules := ⟨[1,3,4,5,6], [], [0,2],
    ![3,0,1,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5,6]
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
      (1, 1, 4) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 4 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Controls.Third
