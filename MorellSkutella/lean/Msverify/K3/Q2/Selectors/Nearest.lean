/-
Literal data for Nearest. Normalized numerators uᵢ share denominator D.
All incidence, weighting, row and path facts are checked in sound.
-/
import Msverify.K3.Q2.Selectors.Data

namespace Msverify.K3.Q2.Selectors.Nearest

abbrev Vertex := Fin 7
abbrev Arc := Fin 20

def edges : List (Vertex × Vertex) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,4),
   (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5),
   (3,6), (4,5), (4,6), (5,6)]

private def prefixes : List (List (List Arc)) :=
  [[[]],
   [[0]],
   [[1],
    [0,6]],
   [[2],
    [1,10],
    [0,6,10]],
   [[3],
    [0,7],
    [1,11],
    [0,6,11],
    [2,14],
    [1,10,14],
    [0,6,10,14]],
   [[4],
    [0,8],
    [1,12],
    [0,6,12],
    [2,15],
    [1,10,15],
    [0,6,10,15],
    [3,17],
    [0,7,17],
    [1,11,17],
    [0,6,11,17],
    [2,14,17],
    [1,10,14,17],
    [0,6,10,14,17]],
   [[5],
    [0,9],
    [1,13],
    [0,6,13],
    [2,16],
    [1,10,16],
    [0,6,10,16],
    [3,18],
    [0,7,18],
    [1,11,18],
    [0,6,11,18],
    [2,14,18],
    [1,10,14,18],
    [0,6,10,14,18],
    [4,19],
    [0,8,19],
    [1,12,19],
    [0,6,12,19],
    [2,15,19],
    [1,10,15,19],
    [0,6,10,15,19],
    [3,17,19],
    [0,7,17,19],
    [1,11,17,19],
    [0,6,11,17,19],
    [2,14,17,19],
    [1,10,14,17,19],
    [0,6,10,14,17,19]]]

def sample : Sample Vertex Arc where
  tail a := (edges.get a).1
  head a := (edges.get a).2
  s := 0
  t := ![4,5,6]
  d := ![9,8,5]
  D := 10764
  u := ![![7198,18,18,3530,0,0,3762,3436,0,0,0,3780,0,0,18,0,0,0,0,0],
      ![10764,0,0,0,0,0,10746,0,18,0,5118,2673,2955,0,1917,3201,0,4590,0,0],
      ![10728,0,0,0,18,18,6174,0,0,4554,18,6138,0,18,0,0,18,2427,3711,2445]]
  rules := ⟨[1,2,3,4,5,7,8,9,10,12,13,14,15,16,17,18,19], [11], [0,6,11],
    ![3,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0]⟩
  arcs := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]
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
      (7, 14, 28) ∧
    Nat.card (Routing sample.tail sample.head sample.s sample.t) = 2744 := by
  rw [sound.table.path_card, sound.table.path_card, sound.table.path_card, sound.table.route_card]
  simp only [Crossing.routes]
  decide +kernel

theorem positive : ∀ a, 0 < sound.X.aggregate a :=
  sound.full_support (by decide +kernel)

end Msverify.K3.Q2.Selectors.Nearest
