import Bipartite.Incidence

/-! Connectivity is equivalent to spanning over any nontrivial commutative ring.
    A path telescopes to the vertex difference. Summing over a component
    detects every missing connection. -/

noncomputable section
open Finset Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} {T : Finset (A × B)}

theorem mem_facets {e : A × B} : points A B e ∈ facets A B T ↔ e ∈ T :=
  Finset.mem_map' (points A B).toEmbedding

theorem facets_iff {p : Point (Label A B)} : p ∈ facets A B T ↔ (p false,p true) ∈ T := by
  obtain ⟨e,rfl⟩ := (points A B).surjective p
  exact mem_facets

variable [DecidableEq A] [DecidableEq B]
variable (R : Type) [CommRing R]

def columns (T : Finset (A × B)) :=
  Submodule.span R (col R '' (facets A B T : Set (Point (Label A B))))

theorem edge_mem {a : A} {b : B} (hab : (a,b) ∈ T) :
    vertex R (inl a : A ⊕ B) - vertex R (inr b : A ⊕ B) ∈ columns R T := by
  rw [← col_vertex]
  exact Submodule.subset_span ⟨_, mem_facets.mpr hab, rfl⟩

theorem adj_mem {u v : A ⊕ B} (h : (graph T).Adj u v) :
    vertex R u - vertex R v ∈ columns R T := by
  rcases u with a | b <;> rcases v with c | d
  · exact False.elim h
  · exact edge_mem R h
  · rw [← neg_sub]
    exact (columns R T).neg_mem (edge_mem R h)
  · exact False.elim h

theorem path_mem {u v : A ⊕ B} (h : (graph T).Reachable u v) :
    vertex R u - vertex R v ∈ columns R T := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => simp
  | cons ha _ ih =>
    have hsum := (columns R T).add_mem (adj_mem R ha) ih
    rwa [sub_add_sub_cancel] at hsum

theorem columns_le (T : Finset (A × B)) :
    columns R T ≤ Submodule.span R (Set.range (col (V := Label A B) R)) :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem columns_eq (h : (graph T).Connected) :
    columns R T = Submodule.span R (Set.range (col (V := Label A B) R)) := by
  refine le_antisymm (columns_le R T) (Submodule.span_le.mpr ?_)
  rintro _ ⟨p,rfl⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (points A B).surjective p
  rw [col_vertex]
  exact path_mem R (h _ _)

theorem index_one (h : (graph T).Connected) : index (facets A B T) = 1 := by
  unfold index
  rw [show Submodule.span ℤ (col ℤ '' (facets A B T : Set (Point (Label A B)))) = _ from
      columns_eq ℤ h, AddSubgroup.relIndex_self]

variable [Fintype A] [Fintype B]

def componentSum (T : Finset (A × B)) (u : A ⊕ B) :
    (Ridge (Label A B) → R) →ₗ[R] R :=
  ∑ v ∈ univ.filter ((graph T).Reachable u), evaluate R v

theorem component_value (u v : A ⊕ B) :
    componentSum R T u (vertex R v) = if (graph T).Reachable u v then 1 else 0 := by
  simp [componentSum, LinearMap.sum_apply, evaluate_vertex]

theorem component_zero (u : A ⊕ B) :
    columns R T ≤ LinearMap.ker (componentSum R T u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := (points A B).surjective p
  have adj : (graph T).Adj (inl a) (inr b) := mem_facets.mp hp
  have h : (graph T).Reachable u (inl a) ↔ (graph T).Reachable u (inr b) :=
    ⟨fun r => r.trans adj.reachable, fun r => r.trans adj.reachable.symm⟩
  apply LinearMap.mem_ker.mpr
  simp only [col_vertex, map_sub, component_value, h, sub_self]

variable [Nonempty A] [Nonempty B]

omit [DecidableEq A] [DecidableEq B] in
theorem complete_connected :
    (graph (univ : Finset (A × B))).Connected := by
  have reach (a : A) (b : B) : (graph (univ : Finset (A × B))).Reachable (inl a) (inr b) :=
    SimpleGraph.Adj.reachable (mem_univ (a,b))
  constructor
  rintro (a|b) (c|d)
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact (reach a b).trans (reach c b).symm
  · exact reach a d
  · exact (reach c b).symm
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact (reach a b).symm.trans (reach a d)

theorem vertex_difference (u v : A ⊕ B) :
    vertex R u - vertex R v ∈ Submodule.span R (Set.range (col (V := Label A B) R)) :=
  columns_le R _ (path_mem R (complete_connected u v))

theorem spanning_iff [Nontrivial R] :
    columns R T = Submodule.span R (Set.range (col (V := Label A B) R)) ↔
    (graph T).Connected := by
  refine ⟨fun h => ?_, columns_eq R⟩
  constructor
  intro u v
  have ha := vertex_difference R u v
  rw [← h] at ha
  have hz := LinearMap.mem_ker.mp (component_zero R u ha)
  by_contra hn
  simp [component_value,hn] at hz

end Ferrers.Bipartite
