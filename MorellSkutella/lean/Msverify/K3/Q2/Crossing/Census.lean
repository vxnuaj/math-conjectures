/-
Exact routing cardinalities. Counts are over the full type of actual
directed paths, with the mathematical lower, mid, and thin rows.
-/
import Msverify.K3.Q2.Crossing.SideExit

namespace Msverify.K3.Q2.Crossing

open JointFractional

section

private theorem card_of_list {α β : Type*} (f : α → β) (l : List β)
    (hinj : Function.Injective f) (hn : l.Nodup) (hmem : ∀ x, f x ∈ l)
    (hdec : ∀ y ∈ l, ∃ x, f x = y) :
    Nat.card α = l.length := by
  classical
  let F : α → ↥l.toFinset := fun x => ⟨f x, List.mem_toFinset.mpr (hmem x)⟩
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact hinj (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := hdec y.val (List.mem_toFinset.mp y.property)
      exact ⟨x, Subtype.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective F hb), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup hn]

variable {V A : Type*} {tail head : A → V} {s : V} {t : Fin 3 → V}
  {tab : V → List (List A)}

theorem Table.path_card (h : Table tail head s t tab) (i : Fin 3) :
    Nat.card (DirectedPath tail head s (t i)) = (tab (t i)).length :=
  card_of_list DirectedPath.arcs _ (fun _ _ he => DirectedPath.ext he) (h.nodup i)
    h.complete (fun _ hl => h.path (i := i) hl)

theorem Table.route_card (h : Table tail head s t tab) :
    Nat.card (Routing tail head s t) = (routes tab t).length :=
  card_of_list encode _ encode_injective h.routes_nodup h.mem_routes (fun _ hl => h.decode hl)

variable [DecidableEq A] {r : Rules A}

theorem Table.count (h : Table tail head s t tab) (r : Rules A)
    (Q : Routing tail head s t → Prop) (P : Result → Bool)
    (hok : ∀ p, P (r.test (encode p)) = true ↔ Q p) :
    Nat.card {p // Q p} = ((routes tab t).map r.test).countP P := by
  rw [List.countP_map, List.countP_eq_length_filter]
  refine card_of_list (fun p => encode p.val) _
    (fun _ _ he => Subtype.ext (encode_injective he)) (h.routes_nodup.filter _) ?_ ?_
  · intro p
    exact List.mem_filter.mpr ⟨h.mem_routes _, (hok p.val).mpr p.property⟩
  · intro y hy
    obtain ⟨hl, hp⟩ := List.mem_filter.mp hy
    obtain ⟨p, rfl⟩ := h.decode hl
    exact ⟨⟨p, (hok p).mp hp⟩, rfl⟩

def lowerOK (r : Rules A) (p : Routing tail head s t) : Prop :=
  ∀ e, r.lower e ≤ (p 0).flow e + (p 1).flow e + (p 2).flow e

def midOK (r : Rules A) (p : Routing tail head s t) : Prop :=
  ∀ e, r.M e → (p 0).flow e + (p 1).flow e ≤ 1

def thinOK (r : Rules A) (p : Routing tail head s t) : Prop :=
  ∀ e, r.T e → (p 0).flow e + (p 1).flow e + (p 2).flow e ≤ 1

noncomputable def routingCounts (tail head : A → V) (s : V) (t : Fin 3 → V)
    (r : Rules A) : Counts :=
  let card := fun (P : Routing tail head s t → Prop) => Nat.card {p // P p}
  ⟨card (fun p => ¬ lowerOK r p), card (fun p => lowerOK r p ∧ ¬ midOK r p),
    card (fun p => lowerOK r p ∧ midOK r p ∧ ¬ thinOK r p),
    card (PathFeasible tail head s t r.T r.M r.lower),
    card (fun p => midOK r p ∧ thinOK r p), card (fun p => lowerOK r p ∧ thinOK r p),
    card (fun p => lowerOK r p ∧ midOK r p)⟩

theorem Table.exact_counts (h : Table tail head s t tab) (hr : r.Covers) :
    routingCounts tail head s t r = census r (routes tab t) := by
  have hn (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  unfold routingCounts census
  dsimp only
  congr 1 <;> apply h.count <;> intro p
  all_goals
    obtain ⟨hl, hm, ht⟩ := Rules.test_correct hr p
    first
    | exact Rules.good_iff hr p
    | simp only [Bool.and_eq_true, hn,
        hl, hm, ht, lowerOK, midOK, thinOK, and_assoc]

end

namespace Small

theorem path_cardinalities :
    (Nat.card (DirectedPath tail head 0 (dest 0)), Nat.card (DirectedPath tail head 0 (dest 1)),
      Nat.card (DirectedPath tail head 0 (dest 2))) = (1, 9, 9) ∧
    Nat.card (Routing tail head 0 dest) = 81 := by
  rw [table.path_card, table.path_card, table.path_card, table.route_card]
  exact sizes

theorem exact_counts : routingCounts tail head 0 dest rules =
    ⟨20, 45, 16, 0, 3, 12, 16⟩ :=
  (table.exact_counts covers).trans counts

end Small

namespace Wide

theorem path_cardinalities :
    (Nat.card (DirectedPath tail head 0 (dest 0)), Nat.card (DirectedPath tail head 0 (dest 1)),
      Nat.card (DirectedPath tail head 0 (dest 2))) = (1, 34, 34) ∧
    Nat.card (Routing tail head 0 dest) = 1156 := by
  rw [table.path_card, table.path_card, table.path_card, table.route_card]
  exact sizes

theorem exact_counts : routingCounts tail head 0 dest rules =
    ⟨285, 646, 225, 0, 46, 182, 225⟩ :=
  (table.exact_counts covers).trans counts

end Wide

namespace Origin

theorem path_cardinalities :
    (Nat.card (DirectedPath tail head 0 (dest 0)), Nat.card (DirectedPath tail head 0 (dest 1)),
      Nat.card (DirectedPath tail head 0 (dest 2))) = (1, 9, 9) ∧
    Nat.card (Routing tail head 0 dest) = 81 := by
  rw [table.path_card, table.path_card, table.path_card, table.route_card]
  exact sizes

theorem exact_counts : routingCounts tail head 0 dest rules =
    ⟨20, 45, 16, 0, 3, 12, 16⟩ :=
  (table.exact_counts covers).trans counts

end Origin

namespace Side

theorem path_cardinalities :
    (Nat.card (DirectedPath tail head 0 (dest 0)), Nat.card (DirectedPath tail head 0 (dest 1)),
      Nat.card (DirectedPath tail head 0 (dest 2))) = (2, 9, 9) ∧
    Nat.card (Routing tail head 0 dest) = 162 := by
  rw [table.path_card, table.path_card, table.path_card, table.route_card]
  exact sizes

theorem exact_counts : routingCounts tail head 0 dest rules =
    ⟨40, 45, 31, 46, 60, 72, 77⟩ :=
  (table.exact_counts covers).trans counts

end Side

namespace Origin

theorem secondary_exact_counts : routingCounts tail head 0 dest secondary =
    ⟨40, 25, 16, 0, 3, 9, 16⟩ :=
  (table.exact_counts (r := secondary) (by unfold Rules.Covers; decide +kernel)).trans
    secondary_counts

end Origin

namespace Side

/-- Count directly against the windows computed from the real commodity flows. -/
theorem literal_count :
    Nat.card {p // PathFeasible tail head 0 dest X.Thin X.Mid X.undiscountedLower p} = 46 := by
  have hT : X.Thin = rules.T := funext (fun e => propext (classes e).1)
  have hM : X.Mid = rules.M := funext (fun e => propext (classes e).2)
  rw [hT, hM, funext lower_eq]
  exact congrArg Counts.accepted exact_counts

end Side

end Msverify.K3.Q2.Crossing
