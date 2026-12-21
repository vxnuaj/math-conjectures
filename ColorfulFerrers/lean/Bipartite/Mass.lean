import Bipartite.Trees

/-! Product-weighted spanning trees of the ordinary graph. -/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type}

/-- Subsets of the allowed edges forming a connected acyclic graph on all vertices. -/
def trees (E : Finset (A × B)) : Finset (Finset (A × B)) :=
  E.powerset.filter fun T => (graph T).IsTree

def count (E : Finset (A × B)) : ℕ := (trees E).card

def treeSum (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  ∑ T ∈ trees E, ∏ e ∈ T, x e.1 * y e.2

theorem mem_trees {E T : Finset (A × B)} : T ∈ trees E ↔ T ⊆ E ∧ (graph T).IsTree := by
  simp [trees]

theorem trees_empty {E : Finset (A × B)} (h : ¬ (graph E).Connected) :
    trees E = ∅ := by
  apply eq_empty_of_forall_notMem
  intro T ht
  obtain ⟨hle,hT⟩ := mem_trees.mp ht
  exact h (hT.connected.mono (graph_mono hle))

theorem count_zero {E : Finset (A × B)} (h : ¬ (graph E).Connected) : count E = 0 := by
  simp [count,trees_empty h]

theorem treeSum_one (E : Finset (A × B)) :
    treeSum (fun _ => 1) (fun _ => 1) E = (count E : ℝ) := by
  simp [treeSum,count]

theorem allowed_iff (E T : Finset (A × B)) :
    (∀ p ∈ facets A B T, ¬ omitted E p) ↔ T ⊆ E := by
  simp only [omitted, not_not]
  constructor
  · exact fun h e he => h _ (mem_facets.mpr he)
  · exact fun h _ hp => h (facets_iff.mp hp)

theorem face_prod (x : A → ℝ) (y : B → ℝ) (T : Finset (A × B)) :
    (∏ p ∈ facets A B T, ∏ i, weight x y i (p i)) = ∏ e ∈ T, x e.1 * y e.2 := by
  change (∏ p ∈ T.map (points A B).toEmbedding, ∏ i, weight x y i (p i)) = _
  rw [prod_map]
  refine prod_congr rfl fun e _ => ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]

theorem mass_eq (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    mass (weight x y) (omitted E) = treeSum x y E := by
  have t : trees E = univ.filter fun T => (graph T).IsTree ∧ T ⊆ E := by
    ext T
    simp [mem_trees,and_comm]
  rw [mass, treeSum, t, sum_filter, ← (facets A B).sum_comp]
  refine sum_congr rfl fun T _ => ?_
  simp only [tree_iff, allowed_iff, face_prod]
  split
  · rename_i h
    simp [index_one h.1.connected]
  · rfl

theorem mass_one (E : Finset (A × B)) :
    mass (V := Label A B) (fun _ _ => 1) (omitted E) = (count E : ℝ) := by
  have h : (fun (i : Bool) (_ : Label A B i) => (1 : ℝ)) =
      weight (fun _ => 1) (fun _ => 1) := by
    funext i
    cases i <;> rfl
  rw [h, mass_eq, treeSum_one]

end Ferrers.Bipartite
