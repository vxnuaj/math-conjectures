import Bipartite.Mass

/-! The vertex-weighted spanning-tree polynomial, factored out of the edge weight. -/

noncomputable section
open Finset Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B]

/-- The exponent at a vertex is its degree in the chosen spanning tree minus one. -/
def poly (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  ∑ T ∈ trees E, ∏ v, (Sum.elim x y v) ^ ((graph T).degree v - 1)

theorem poly_one (E : Finset (A × B)) :
    poly (fun _ => 1) (fun _ => 1) E = (count E : ℝ) := by
  have h : (Sum.elim (fun (_ : A) => (1 : ℝ)) (fun (_ : B) => 1)) = fun _ => 1 := by
    funext v
    cases v <;> rfl
  simp [poly,h,count]

theorem poly_zero {E : Finset (A × B)} (h : ¬ (graph E).Connected) :
    ∀ x y, poly x y E = 0 := by
  simp [poly,trees_empty h]

theorem left_degree [DecidableEq A] (T : Finset (A × B)) (a : A) :
    (T.filter (fun e => e.1 = a)).card = (graph T).degree (inl a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun e _ => inr e.2) ?_ ?_ ?_
  · rintro ⟨c,b⟩ he
    obtain ⟨he',rfl⟩ := mem_filter.mp he
    exact ((graph T).mem_neighborFinset _ _).mpr he'
  · rintro ⟨c,b⟩ he ⟨d,i⟩ hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) (inr.inj h)
  · rintro (c|b) h
    · exact False.elim (((graph T).mem_neighborFinset _ _).mp h)
    · exact ⟨(a,b),mem_filter.mpr ⟨((graph T).mem_neighborFinset _ _).mp h, rfl⟩,rfl⟩

theorem right_degree [DecidableEq B] (T : Finset (A × B)) (b : B) :
    (T.filter (fun e => e.2 = b)).card = (graph T).degree (inr b) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun e _ => inl e.1) ?_ ?_ ?_
  · rintro ⟨a,d⟩ he
    obtain ⟨he',rfl⟩ := mem_filter.mp he
    exact ((graph T).mem_neighborFinset _ _).mpr he'
  · rintro ⟨a,c⟩ he ⟨i,d⟩ hf h
    exact Prod.ext (inl.inj h) ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  · rintro (a|d) h
    · exact ⟨(a,b),mem_filter.mpr ⟨((graph T).mem_neighborFinset _ _).mp h, rfl⟩,rfl⟩
    · exact False.elim (((graph T).mem_neighborFinset _ _).mp h)

theorem edge_product (x : A → ℝ) (y : B → ℝ) (T : Finset (A × B)) :
    (∏ e ∈ T, x e.1 * y e.2) = ∏ v, (Sum.elim x y v) ^ (graph T).degree v := by
  rw [prod_mul_distrib, ← prod_fiberwise' T Prod.fst x, ← prod_fiberwise' T Prod.snd y,
    Fintype.prod_sum_type]
  simp only [prod_const, Sum.elim_inl, Sum.elim_inr]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun a _ => congrArg (fun n => x a ^ n) (left_degree T a))
    (prod_congr rfl fun b _ => congrArg (fun n => y b ^ n) (right_degree T b))

variable [Nonempty A] [Nonempty B]

theorem treeSum_poly (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    treeSum x y E = ((∏ a, x a) * (∏ b, y b)) * poly x y E := by
  have hz : (∏ v, Sum.elim x y v) = (∏ a, x a) * (∏ b, y b) := Fintype.prod_sum_type _
  rw [treeSum, poly, mul_sum, ← hz]
  refine sum_congr rfl fun T ht => ?_
  rw [edge_product, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  haveI : Nontrivial (A ⊕ B) := by
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨inl a, inr b, by simp⟩
  have h := (mem_trees.mp ht).2.connected.preconnected.degree_pos_of_nontrivial v
  rw [← pow_succ', Nat.sub_add_cancel h]

end Ferrers.Bipartite
