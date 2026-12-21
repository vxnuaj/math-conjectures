/- The nine-arc cost example of CostCounterexample.lean.
See CostTopology.md for the dart cycles and the undirected subdivision. -/
import Msverify.EstablishedBounds.CostQuestion
import Msverify.ExternalInputs.Planar.Graph
import Msverify.ExternalInputs.SeriesParallel.Blocks

namespace Msverify.EstablishedBounds.CostInstance
open Vertex Arc
namespace Topology

open Planar.Euler

abbrev Dart := Arc ⊕ Arc
def loc : Dart → Vertex := Sum.elim tail head

/-- Darts are listed from position zero at each vertex. -/
def pos : Dart → ℕ
  | .inl su | .inl uv | .inl vt1 | .inl wt2 | .inr vt1 | .inr wt2 | .inr wt3 => 1
  | .inl st2 | .inl ut3 | .inl vw | .inl wt3 => 2
  | _ => 0

def next : Dart → Dart
  | .inl st2 => .inl st1
  | .inl su => .inl st2
  | .inl st1 => .inl su
  | .inr su => .inl uv
  | .inl uv => .inl ut3
  | .inl ut3 => .inr su
  | .inr uv => .inl vt1
  | .inl vt1 => .inl vw
  | .inl vw => .inr uv
  | .inr vw => .inl wt2
  | .inl wt2 => .inl wt3
  | .inl wt3 => .inr vw
  | .inr st1 => .inr vt1
  | .inr vt1 => .inr st1
  | .inr st2 => .inr wt2
  | .inr wt2 => .inr st2
  | .inr ut3 => .inr wt3
  | .inr wt3 => .inr ut3

def rot : Equiv.Perm Dart where
  toFun := next
  invFun := next^[5]
  left_inv := by intro d; cases d with | inl a | inr a => cases a <;> rfl
  right_inv := by intro d; cases d with | inl a | inr a => cases a <;> rfl

theorem local_order : Rotation loc pos rot := by
  constructor
  · decide +kernel
  · decide +kernel

theorem vertex_count : Nat.card (Vertices loc) = 7 := by
  have hs : Function.Surjective loc := by
    show ∀ y, ∃ x, loc x = y
    decide +kernel
  rw [Vertices, Set.range_eq_univ.mpr hs, Nat.card_congr (Equiv.Set.univ Vertex),
    Nat.card_eq_fintype_card]
  decide

/-- A label constant on successive darts classifies all orbits if each
dart reaches the chosen representative of its label. -/
theorem orbit_count {D B : Type} (f : D → D) (label : D → B) (rep : B → D)
    (step : ∀ x, label (f x) = label x) (section_eq : ∀ b, label (rep b) = b)
    (reach : ∀ x, ∃ n : ℕ, f^[n] x = rep (label x)) :
    Nat.card (Quot (fun x y => f x = y)) = Nat.card B := by
  let r := fun x y => f x = y
  have walk (n : ℕ) (x : D) : Quot.mk r (f^[n] x) = Quot.mk r x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih]
      exact (Quot.sound (r := r) (show r x (f x) from rfl)).symm
  let e : Quot r ≃ B := {
    toFun := Quot.lift label (by rintro x _ rfl; exact (step x).symm)
    invFun := fun b => Quot.mk r (rep b)
    left_inv := by
      intro q
      refine Quot.inductionOn q fun x => ?_
      change Quot.mk r (rep (label x)) = Quot.mk r x
      obtain ⟨n,hn⟩ := reach x
      rw [← hn]
      exact walk n x
    right_inv := section_eq }
  exact Nat.card_congr e

theorem edge_count : Nat.card (Edges (@Sum.swap Arc Arc)) = 9 := by
  refine (orbit_count Sum.swap (Sum.elim id id : Dart → Arc) Sum.inl ?_ ?_ ?_).trans ?_
  · rintro (a|a) <;> rfl
  · intro a; rfl
  · rintro (a|a)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rw [Nat.card_eq_fintype_card]
    decide

def face : Dart → Fin 4
  | .inl su | .inl uv | .inl vt1 | .inr st1 => 0
  | .inl st2 | .inr wt2 | .inl wt3 | .inr ut3 | .inr su => 1
  | .inl st1 | .inr vt1 | .inl vw | .inl wt2 | .inr st2 => 2
  | .inl ut3 | .inr wt3 | .inr vw | .inr uv => 3

def start : Fin 4 → Dart := ![.inl su,.inl st2,.inl st1,.inl ut3]

theorem face_count : Nat.card (Faces rot Sum.swap) = 4 := by
  let f : Dart → Dart := fun x => rot (Sum.swap x)
  refine (orbit_count f face start ?_ ?_ ?_).trans (Nat.card_fin 4)
  · unfold f
    decide +kernel
  · decide +kernel
  · have h : ∀ x, ∃ n : Fin 5, (fun y : Dart => rot (Sum.swap y))^[n.val] x =
        start (face x) := by decide +kernel
    intro x
    obtain ⟨n,hn⟩ := h x
    exact ⟨n.val,hn⟩

theorem component_count : Nat.card (Components loc Sum.swap) = 1 := by
  let cls : Dart → Components loc Sum.swap := Quot.mk _
  have atVertex {x y} (h : loc x = loc y) : cls x = cls y := Quot.sound (Or.inl h)
  have across (a : Arc) : cls (.inr a) = cls (.inl a) := Quot.sound (Or.inr rfl)
  let root := cls (.inl su)
  have move (a : Arc) (h : ∀ x, loc x = tail a → cls x = root) :
      ∀ x, loc x = head a → cls x = root :=
    fun x hx => (atVertex (y := .inr a) hx).trans ((across a).trans (h _ rfl))
  have hs : ∀ x, loc x = s → cls x = root := fun _ h => atVertex h
  have hu := move su hs
  have hv := move uv hu
  have hw := move vw hv
  have all (z : Vertex) : ∀ x, loc x = z → cls x = root := by
    cases z
    · exact hs
    · exact hu
    · exact hv
    · exact hw
    · exact move st1 hs
    · exact move st2 hs
    · exact move ut3 hu
  exact Nat.card_eq_one_iff_exists.mpr ⟨root,fun q =>
    Quot.inductionOn q (fun x => all (loc x) x rfl)⟩

end Topology

open Topology

theorem planar : Planar.Graph tail head := by
  refine ⟨pos,?_,?_,?_,rot,local_order,?_⟩
  · exact (show ∀ x y, loc x = loc y → pos x = pos y → x = y by decide +kernel)
  · rintro (a|a) <;> rfl
  · decide
  · change Nat.card (Planar.Euler.Vertices loc) + Nat.card (Planar.Euler.Faces rot Sum.swap) =
      Nat.card (Planar.Euler.Edges (@Sum.swap Arc Arc)) +
      2 * Nat.card (Planar.Euler.Components loc Sum.swap)
    rw [vertex_count,face_count,edge_count,component_count]

namespace Topology

/-- In each directed block the entrance has an exit arc. Any head
apart from the block exit has an outgoing arc in the block as well. -/
theorem block_exits {V A : Type*} [DecidableEq V] [DecidableEq A]
    {u v : A → V} {p q : V} {U : Finset V} {F : Finset A}
    (h : SeriesParallel.Block u v p q U F) :
    (∃ a ∈ F, u a = p) ∧
    ∀ a ∈ F, v a = q ∨ ∃ b ∈ F, u b = v a := by
  induction h with
  | arc a _ => simp
  | series _ _ _ _ _ _ _ l r =>
    obtain ⟨a,ha,he⟩ := l.1
    refine ⟨⟨a,Finset.mem_union_left _ ha,he⟩,?_⟩
    intro b hb
    rcases Finset.mem_union.mp hb with hL | hR
    · right
      rcases l.2 b hL with h | ⟨c,hc,eq⟩
      · obtain ⟨c,hc,eq⟩ := r.1
        exact ⟨c,Finset.mem_union_right _ hc,eq.trans h.symm⟩
      · exact ⟨c,Finset.mem_union_left _ hc,eq⟩
    · rcases r.2 b hR with h | ⟨c,hc,eq⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,Finset.mem_union_right _ hc,eq⟩
  | parallel _ _ _ _ l r =>
    obtain ⟨a,ha,he⟩ := l.1
    refine ⟨⟨a,Finset.mem_union_left _ ha,he⟩,?_⟩
    intro b hb
    rcases Finset.mem_union.mp hb with hL | hR
    · rcases l.2 b hL with h | ⟨c,hc,eq⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,Finset.mem_union_left _ hc,eq⟩
    · rcases r.2 b hR with h | ⟨c,hc,eq⟩
      · exact Or.inl h
      · exact Or.inr ⟨c,Finset.mem_union_right _ hc,eq⟩

/-- Ignore the orientation of one arc, retaining its identity. -/
def Joins {V A : Type*} (u v : A → V) (a : A) (x y : V) : Prop :=
  (u a = x ∧ v a = y) ∨ (u a = y ∧ v a = x)

/-- Exactly the subdivision of K₄ on 0,1,2,3 that inserts one vertex
on each of 02,03,13. The two bijections account for every vertex and arc. -/
def ThreeEdgeSubdivision {V A : Type*} (u v : A → V) : Prop :=
  ∃ b : Fin 7 ≃ V, ∃ e : Fin 9 ≃ A,
    Joins u v (e 0) (b 0) (b 1) ∧
    Joins u v (e 1) (b 1) (b 2) ∧
    Joins u v (e 2) (b 2) (b 3) ∧
    Joins u v (e 3) (b 0) (b 4) ∧ Joins u v (e 4) (b 4) (b 2) ∧
    Joins u v (e 5) (b 0) (b 5) ∧ Joins u v (e 6) (b 5) (b 3) ∧
    Joins u v (e 7) (b 1) (b 6) ∧ Joins u v (e 8) (b 6) (b 3)

def vertices : Fin 7 ≃ Vertex where
  toFun := ![s,u,v,w,t1,t2,t3]
  invFun := fun | s => 0 | u => 1 | v => 2 | w => 3 | t1 => 4 | t2 => 5 | t3 => 6
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro z; cases z <;> rfl

def arcs : Fin 9 ≃ Arc where
  toFun := ![su,uv,vw,st1,vt1,st2,wt2,ut3,wt3]
  invFun := fun
    | su => 0 | uv => 1 | vw => 2 | st1 => 3 | vt1 => 4
    | st2 => 5 | wt2 => 6 | ut3 => 7 | wt3 => 8
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro z; cases z <;> rfl

end Topology

theorem k4_subdivision : ThreeEdgeSubdivision tail head := by
  refine ⟨vertices,arcs,?_⟩
  unfold Joins
  decide

theorem not_series_parallel : ¬ SeriesParallel.Graph tail head := by
  rintro ⟨p,q,U,h⟩
  have sink (a : Arc) (hs : ∀ b, tail b ≠ head a) : head a = q := by
    rcases (block_exits h).2 a (Finset.mem_univ _) with eq | ⟨b,_,hb⟩
    · exact eq
    · exact (hs b hb).elim
  have ht : t1 = q ∧ t2 = q ∧ t3 = q :=
    ⟨sink st1 (by decide),sink st2 (by decide),sink ut3 (by decide)⟩
  exact (show t1 ≠ t2 by decide) (ht.1.trans ht.2.1.symm)

/-- The planar example satisfies equation (1) and the two-sided load
conclusion. Every upper-feasible routing strictly increases its cost. -/
theorem planar_cost_example :
    Planar.Graph tail head ∧ ¬ SeriesParallel.Graph tail head ∧
    ThreeEdgeSubdivision tail head ∧
    C1.Acyclic tail head ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧
    (∀ i, 0 < d i) ∧ C1.EquationOne tail head s t d x ∧
    (∀ a, 0 ≤ c a) ∧ C1.Good tail head s t d x ∧ cost c x = 58 ∧
    ∀ p : Routing tail head s t, (∀ a, routingLoad tail head d p a ≤ x a + C1.largest d) →
      60 ≤ cost c (routingLoad tail head d p) := by
  refine ⟨planar,not_series_parallel,k4_subdivision,
    (C1.ranked_iff_acyclic _ _).mp graph_is_acyclic,injective,distinct,
    fun i => realDemand_positive (idx i),input,?_,good,real_fractional_cost_exact,cost_lower⟩
  intro a
  unfold c
  exact_mod_cast arcCost_nonneg a

end Msverify.EstablishedBounds.CostInstance
