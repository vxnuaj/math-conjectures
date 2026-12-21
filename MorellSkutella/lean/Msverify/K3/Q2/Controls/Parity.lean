/-
Individual-support preservation fails on a jointly feasible half-flow
with every arc thin. In fact every integral solution changes label one.
-/
import Msverify.K3.Q2.Controls.Checks

namespace Msverify.K3.Q2.Controls.Parity

open Crossing JointFractional LastAnchor

abbrev Vertex := Fin 16
abbrev Arc := Fin 22

def edges : List (Vertex × Vertex) :=
  [(0,1),(0,3),(0,5),(0,7),(1,2),(2,5),(2,9),(3,4),(4,7),(4,11),(5,6),
   (6,9),(6,13),(7,8),(8,11),(8,13),(9,10),(10,14),(10,15),(11,12),(12,14),(12,15)]

def tail (a : Arc) := (edges.get a).1
def head (a : Arc) := (edges.get a).2
def dest : Fin 3 → Vertex := ![13,14,15]

def rules : Rules Arc :=
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21], [], [], fun _ => 0⟩

def paths : Fin 3 → Mixture Arc :=
  ![[(1,[0,4,5,10,12]), (1,[1,7,8,13,15])],
    [(1,[0,4,6,16,17]), (1,[1,7,9,19,20])],
    [(1,[2,10,11,16,18]), (1,[3,13,14,19,21])]]

private def prefixes : List (List (List Arc)) :=
  [[[]], [[0]], [[0,4]], [[1]], [[1,7]],
   [[2],[0,4,5]], [[2,10],[0,4,5,10]],
   [[3],[1,7,8]], [[3,13],[1,7,8,13]],
   [[0,4,6],[2,10,11],[0,4,5,10,11]],
   [[0,4,6,16],[2,10,11,16],[0,4,5,10,11,16]],
   [[1,7,9],[3,13,14],[1,7,8,13,14]],
   [[1,7,9,19],[3,13,14,19],[1,7,8,13,14,19]],
   [[2,10,12],[0,4,5,10,12],[3,13,15],[1,7,8,13,15]],
   [[0,4,6,16,17],[2,10,11,16,17],[0,4,5,10,11,16,17],
    [1,7,9,19,20],[3,13,14,19,20],[1,7,8,13,14,19,20]],
   [[0,4,6,16,18],[2,10,11,16,18],[0,4,5,10,11,16,18],
    [1,7,9,19,21],[3,13,14,19,21],[1,7,8,13,14,19,21]]]

def tab (v : Vertex) : List (List Arc) := prefixes.get v

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem table : Table tail head 0 dest tab := by constructor <;> decide +kernel

theorem graph : IsRankedDAG tail head ∧ (∀ i, dest i ≠ 0) ∧ Function.Injective dest := by
  refine ⟨⟨Fin.val,by decide +kernel⟩,by decide +kernel,?_⟩
  exact fun _ _ => (show ∀ i j, dest i = dest j → i = j by decide +kernel) _ _

theorem rows : Rows rules.T rules.M rules.lower 2 := by
  apply rows_of_bounds <;> decide +kernel

theorem covers : rules.Covers := by unfold Rules.Covers; decide +kernel

theorem half : Witness tab dest rules 2 paths := by constructor <;> decide +kernel

noncomputable def y := point 2 paths

theorem joint : Feasible tail head 0 dest rules.T rules.M rules.lower y :=
  half.feasible table

theorem aggregate_support (a : Arc) : 0 < y 0 a + y 1 a + y 2 a := half.positive_total a

def own (i : Fin 3) (P : DirectedPath tail head 0 (dest i)) :=
  ∀ a ∈ P.arcs, 0 < y i a

def allowed (i : Fin 3) (l : List Arc) := l.all (fun a => decide (0 < mass (paths i) a))

theorem allowed_iff (i : Fin 3) (P : DirectedPath tail head 0 (dest i)) :
    allowed i P.arcs = true ↔ own i P := by
  simp only [allowed, List.all_eq_true, decide_eq_true_eq, own, y, point, scaled]
  simp

theorem exactly (i : Fin 3) :
    (tab (dest i)).filter (allowed i) = (paths i).map Prod.snd := by
  exact (show ∀ i, (tab (dest i)).filter (allowed i) = (paths i).map Prod.snd by decide +kernel) i

theorem own_count (i : Fin 3) :
    Nat.card {P // own i P} = 2 := by
  let l := (tab (dest i)).filter (allowed i)
  let F : {P // own i P} → {p // p ∈ l} :=
    fun P => ⟨P.val.arcs, List.mem_filter.mpr ⟨table.complete _, (allowed_iff i _).mpr P.property⟩⟩
  have hb : Function.Bijective F := by
    refine ⟨fun _ _ he => Subtype.ext (DirectedPath.ext (congrArg Subtype.val he)), ?_⟩
    rintro ⟨r, hr⟩
    obtain ⟨hm,ha⟩ := List.mem_filter.mp hr
    obtain ⟨p,rfl⟩ := table.path (i := i) hm
    exact ⟨⟨p, (allowed_iff i p).mp ha⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb)]
  refine (Selectors.card_of_exact _ l ((table.nodup i).filter _) (fun _ => Iff.rfl)).trans ?_
  unfold l
  rw [exactly]
  fin_cases i <;> decide +kernel

abbrev Good (p : Routing tail head 0 dest) :=
  PathFeasible tail head 0 dest rules.T rules.M rules.lower p

theorem first_changes (p : Routing tail head 0 dest) (hp : Good p) : ¬ own 0 (p 0) := by
  have h : ∀ l ∈ routes tab dest, (rules.test l).good = true →
      allowed 0 l.1 ≠ true := by decide +kernel
  exact fun ho => h (encode p) (table.mem_routes p)
    ((Rules.good_iff covers p).mpr hp) ((allowed_iff 0 _).mpr ho)

theorem obstruction : ¬ ∃ p, Good p ∧ ∀ i, own i (p i) :=
  fun ⟨p,hp,ho⟩ => first_changes p hp (ho 0)

def explicit : Triple Arc :=
  ([2,10,12], [0,4,6,16,17], [1,7,8,13,14,19,21])

theorem control : ∃ p, Good p ∧ encode p = explicit := by
  have hh : explicit ∈ routes tab dest := by decide +kernel
  obtain ⟨p, hp⟩ := table.decode hh
  exact ⟨p, (Rules.good_iff covers p).mp (by rw [hp]; decide +kernel), hp⟩

theorem only_first : ∃ p, Good p ∧ own 1 (p 1) ∧ own 2 (p 2) := by
  let l : Triple Arc := ([2,10,12], [0,4,6,16,17], [3,13,14,19,21])
  have hh : l ∈ routes tab dest := by decide +kernel
  obtain ⟨p, hp⟩ := table.decode hh
  refine ⟨p, (Rules.good_iff covers p).mp (by rw [hp]; decide +kernel),
    (allowed_iff 1 _).mp ?_, (allowed_iff 2 _).mp ?_⟩
  · change allowed 1 (encode p).2.1 = true
    rw [hp]
    decide +kernel
  · change allowed 2 (encode p).2.2 = true
    rw [hp]
    decide +kernel

theorem counts :
    (Nat.card (DirectedPath tail head 0 (dest 0)), Nat.card (DirectedPath tail head 0 (dest 1)),
      Nat.card (DirectedPath tail head 0 (dest 2))) = (4,6,6) ∧
    Nat.card (Routing tail head 0 dest) = 144 ∧ Nat.card {p // Good p} = 12 := by
  rw [table.path_card, table.path_card, table.path_card, table.route_card,
    table.count rules Good Result.good (Rules.good_iff covers)]
  decide +kernel

end Msverify.K3.Q2.Controls.Parity
