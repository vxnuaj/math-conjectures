import Completion.Continuity
import Completion.Maximum

/-! The graph invariant, the signed tree sum and the colorful edit
distance on the same pair of labeled vertex sets. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Ferrers.Bipartite
open Article
variable {A B : Type} [Fintype A] [Fintype B]

/-- A simple graph on the two parts with no edges inside either part. -/
def Across (G : SimpleGraph (A ⊕ B)) :=
  (∀ a c, ¬G.Adj (inl a) (inl c)) ∧ ∀ b d, ¬G.Adj (inr b) (inr d)

def edgeSet (G : SimpleGraph (A ⊕ B)) := univ.filter fun (p : A × B) => G.Adj (inl p.1) (inr p.2)

theorem graph_edges (G : SimpleGraph (A ⊕ B)) (h : Across G) : graph (edgeSet G) = G := by
  ext (a|b) (c|d)
  · exact iff_of_false id (h.1 a c)
  · change (a,d) ∈ edgeSet G ↔ _
    simp [edgeSet]
  · change (c,b) ∈ edgeSet G ↔ _
    simp only [edgeSet,mem_filter,mem_univ,true_and]
    exact G.adj_comm _ _
  exact iff_of_false id (h.2 b d)

theorem edges_graph (E : Finset (A × B)) : edgeSet (graph E) = E := by
  ext ⟨a,b⟩
  exact (mem_filter.trans (and_iff_right (mem_univ (a,b))))

omit [Fintype A] [Fintype B] in
theorem across_graph (E : Finset (A × B)) : Across (graph E) := ⟨fun _ _ => id,fun _ _ => id⟩

variable [DecidableEq A] [DecidableEq B] (E : Finset (A × B))

theorem allowed_points : available (omitted E) = facets A B E := by
  ext p
  simp [available,omitted,facets_iff]

theorem all_omitted (T : Rel (Label A B)) :
    ∃ D : Finset (A × B), T = omitted D := by
  refine ⟨(facets A B).symm (available T),?_⟩
  have e := allowed_points ((facets A B).symm (available T))
  rw [Equiv.apply_symm_apply] at e
  exact (missing T).symm.trans ((congrArg (fun F => fun x => x ∉ F) e.symm).trans (missing _))

variable [Nonempty A] [Nonempty B] (e : Bool ≃ Fin (Fintype.card Bool))
  {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)

theorem signed_tree :
    Signed.SpanningTree e (facets A B E) ↔ (graph E).IsTree := by
  rw [Signed.tree_iff,tree_iff]

theorem homology_trivial (hc : (graph E).Connected) :
    Subsingleton (Signed.Homology e (facets A B E)) :=
  (Nat.card_eq_one_iff_unique.mp ((Signed.order_eq_index e _).trans (index_one hc))).1

theorem signed_treeSum (x : A → ℝ) (y : B → ℝ) :
    Signed.tau e (weight x y) (facets A B E) = treeSum x y E := by
  rw [← allowed_points,Signed.tau_eq_mass,missing,mass_eq]

theorem signed_count :
    Signed.tau e (fun _ _ => 1) (facets A B E) = (count E : ℝ) := by
  rw [← allowed_points,Signed.tau_eq_mass,missing,mass_one]

theorem signed_ratio : R e (weight x y) (weight_pos hx hy) (omitted E) = weightedRatio x y E := by
  let o := points A B (Classical.arbitrary A,Classical.arbitrary B)
  rw [R_eq o,graph_normalization hx hy]

theorem unit_ratio :
    R (V := Label A B) e (fun _ _ => 1) (fun _ _ => one_pos) (omitted E) = ferrersRatio E := by
  have eq : (fun (i : Bool) (_ : Label A B i) => (1:ℝ)) = weight (fun _ => 1) (fun _ => 1) := by
    funext i; cases i <;> rfl
  simpa only [← eq,weighted_one] using
    signed_ratio E e (fun _ => one_pos) (fun _ => one_pos)

theorem active :
    0 < H (normal (weight x y) (weight_pos hx hy)) (omitted E) ↔ Live E := by
  let o := points A B (Classical.arbitrary A,Classical.arbitrary B)
  rw [H_eq _ o,density_live hx hy]

theorem unit_active :
    0 < H (normal (V := Label A B) (fun _ _ => 1) (fun _ _ => one_pos)) (omitted E) ↔ Live E := by
  have eq : (fun (i : Bool) (_ : Label A B i) => (1:ℝ)) = weight (fun _ => 1) (fun _ => 1) := by
    funext i; cases i <;> rfl
  simpa only [← eq] using active E (fun _ => one_pos) (fun _ => one_pos)

theorem colorful_cost (D : Finset (A × B)) :
    Stab.edits (normal (weight x y) (weight_pos hx hy)) (omitted E) (omitted D) = cost x y E D := by
  rw [Stab.edits,← (points A B).sum_comp,Fintype.sum_prod_type_right,cost,rawCost,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun a _ => ?_
  simp only [Stab.wt,Fintype.prod_bool,normal,weight,omitted,points_left,points_right,change,
    mem_symmDiff]
  by_cases g : (a,b) ∈ E <;> by_cases h : (a,b) ∈ D <;> simp [g,h,div_eq_mul_inv] <;> ring

theorem colorful_distance :
    rho (normal (weight x y) (weight_pos hx hy)) (omitted E) = distance x y E := by
  apply le_antisymm
  · obtain ⟨D,hn,hD⟩ := distance_eq x y E
    rw [hD,← colorful_cost E hx hy]
    exact rho_le _ _ _ ((ample_iff_nested _).mpr hn)
  obtain ⟨T,ht,he⟩ := nearest (normal (weight x y) (weight_pos hx hy)) (omitted E)
  obtain ⟨D,rfl⟩ := all_omitted T
  rw [he,colorful_cost E hx hy]
  exact distance_le _ _ _ _ ((ample_iff_nested _).mp ht)

theorem colorful_stability (h : Live E) :
    R e (weight x y) (weight_pos hx hy) (omitted E) ≤
    Real.exp (-(rho (normal (weight x y) (weight_pos hx hy)) (omitted E) ^ 3 / 64)) := by
  rw [signed_ratio E e hx hy,colorful_distance E hx hy]
  exact (weighted_stability hx hy E h).1.trans (weighted_stability hx hy E h).2.1

end Ferrers.Bipartite
