import Completion.Graph
import Mathlib.Algebra.MvPolynomial.Eval

/-! The six-cycle in §12 of the companion note. The two polynomials specialize to
the sides of the weighted graph inequality. Their squarefree coefficients count
edge deletions and ordered pairs of perfect matchings, respectively. -/

noncomputable section
open Finset Sum MvPolynomial
open scoped Classical
namespace Ferrers.Bipartite.SixCycle

abbrev Vertex := Fin 3 ⊕ Fin 3
abbrev Edge := Fin 3 × Fin 3

/-- The six-cycle in cyclic order L0, R1, L2, R0, L1, R2. -/
def edges : Finset Edge := univ.filter fun e => e.1 ≠ e.2

theorem edges_card : edges.card = 6 := by decide

/-- Multiplication by the sums of the variables on the two sides. -/
def treePoly : MvPolynomial Vertex ℝ :=
  (∑ a, X (inl a)) * (∑ b, X (inr b)) *
    ∑ T ∈ trees edges, ∏ v, X v ^ ((graph T).degree v - 1)

/-- One sum of neighbor variables for each vertex in each part. -/
def neighborPoly : MvPolynomial Vertex ℝ :=
  (∏ a, ∑ b ∈ univ.filter (fun b => (a,b) ∈ edges), X (inr b)) *
    ∏ b, ∑ a ∈ univ.filter (fun a => (a,b) ∈ edges), X (inl a)

def squarefree : Vertex →₀ ℕ := Finsupp.indicator univ (fun _ _ => 1)

theorem squarefree_apply (v : Vertex) : squarefree v = 1 :=
  Finsupp.indicator_of_mem (mem_univ v) _

theorem eval_treePoly (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) treePoly = (∑ a, x a) * (∑ b, y b) * poly x y edges := by
  simp only [treePoly, poly, map_mul, map_sum, map_prod, map_pow, eval_X, elim_inl, elim_inr]

theorem eval_neighborPoly (x y : Fin 3 → ℝ) :
    eval (Sum.elim x y) neighborPoly = volume x y edges := by
  simp only [neighborPoly, volume, leftMass, rightMass, map_mul, map_sum, map_prod, eval_X,
    elim_inl, elim_inr]

/-- Each edge contributes one to the sum of degrees on each side. -/
theorem tree_iff_five (T : Finset Edge) :
    (graph T).IsTree ↔ (graph T).Connected ∧ T.card = 5 := by
  have hl : T.card = ∑ i, (T.filter fun e => e.1 = i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)
  have hr : T.card = ∑ i, (T.filter fun e => e.2 = i).card :=
    card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => mem_univ _)
  have hd := (graph T).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, SimpleGraph.edgeFinset_card] at hd
  simp only [← left_degree, ← right_degree, ← hl, ← hr] at hd
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  apply and_congr Iff.rfl
  omega

/-- Deleting (a,b) leaves the spanning path La, Rc, Lb, Ra, Lc, Rb,
where c is the index different from a and b. -/
theorem connected_erase (a b : Fin 3) (h : (a,b) ∈ edges) :
    (graph (edges.erase (a,b))).Connected := by
  have path : ∀ i j : Fin 3, (i,j) ∈ edges → ∃ k : Fin 3,
      (∀ x, x = i ∨ x = j ∨ x = k) ∧
      (i,k) ∈ edges.erase (i,j) ∧ (j,k) ∈ edges.erase (i,j) ∧
      (j,i) ∈ edges.erase (i,j) ∧ (k,i) ∈ edges.erase (i,j) ∧ (k,j) ∈ edges.erase (i,j) := by
    decide
  obtain ⟨c, all, ac, bc, ba, ca, cb⟩ := path a b h
  let G := graph (edges.erase (a,b))
  have step {i j : Fin 3} (e : (i,j) ∈ edges.erase (a,b)) : G.Reachable (inl i) (inr j) :=
    SimpleGraph.Adj.reachable e
  have rc := step ac
  have lb := rc.trans (step bc).symm
  have ra := lb.trans (step ba)
  have lc := ra.trans (step ca).symm
  have rb := lc.trans (step cb)
  have reach : ∀ v, G.Reachable (inl a) v := by
    rintro (i|j)
    · rcases all i with rfl|rfl|rfl
      · exact .rfl
      · exact lb
      · exact lc
    · rcases all j with rfl|rfl|rfl
      · exact ra
      · exact rb
      · exact rc
  constructor
  exact fun u v => (reach u).symm.trans (reach v)

theorem trees_eq : trees edges = edges.image edges.erase := by
  ext T
  rw [mem_trees, tree_iff_five, mem_image]
  constructor
  · rintro ⟨sub, _, card⟩
    obtain ⟨e, he, hn⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < edges.card by rw [card, edges_card]; decide)
    exact ⟨e, he, (eq_of_subset_of_card_le (subset_erase.mpr ⟨sub, hn⟩)
      (by rw [card_erase_of_mem he, card, edges_card])).symm⟩
  · rintro ⟨⟨a,b⟩, h, rfl⟩
    exact ⟨erase_subset _ _, connected_erase a b h, by rw [card_erase_of_mem h, edges_card]⟩

/-- A path contributes once, by choosing exactly the endpoints of the missing edge. -/
theorem path_coeff (a b i j : Fin 3) (h : (a,b) ∈ edges) :
    coeff squarefree (X (inl i) * X (inr j) *
      ∏ v, X v ^ ((graph (edges.erase (a,b))).degree v - 1) : MvPolynomial Vertex ℝ) =
      if i = a ∧ j = b then 1 else 0 := by
  have left : ∀ a b : Fin 3, (a,b) ∈ edges → ∀ i : Fin 3,
      (∀ x, (if i = x then 1 else 0) +
        (((edges.erase (a,b)).filter fun e => e.1 = x).card - 1) = 1) ↔ i = a := by
    decide
  have right : ∀ a b : Fin 3, (a,b) ∈ edges → ∀ j : Fin 3,
      (∀ x, (if j = x then 1 else 0) +
        (((edges.erase (a,b)).filter fun e => e.2 = x).card - 1) = 1) ↔ j = b := by
    decide
  rw [prod_X_pow, X, X, monomial_mul, monomial_mul, coeff_monomial]
  simp [Finsupp.ext_iff, Sum.forall, squarefree_apply, Finsupp.single_apply,
    ← left_degree, ← right_degree, left a b h, right a b h]

theorem tree_coeff : coeff squarefree treePoly = 6 := by
  rw [treePoly, trees_eq, sum_image (erase_injOn edges), mul_sum, coeff_sum]
  calc
    _ = ∑ _e ∈ edges, (1 : ℝ) := by
      refine sum_congr rfl ?_
      rintro ⟨a,b⟩ h
      simp only [sum_mul, mul_sum, coeff_sum, path_coeff a b _ _ h]
      simp [ite_and]
    _ = 6 := by simp [edges_card]

/-- One neighbor chosen independently at each vertex on a given side. -/
def choices : Finset (Fin 3 → Fin 3) :=
  Fintype.piFinset (fun i : Fin 3 => univ.filter fun j => i ≠ j)

/-- A choice gives a perfect matching when each opposite vertex occurs once. -/
abbrev Matching (f : Fin 3 → Fin 3) : Prop :=
  ∀ i, (∑ k, if f k = i then (1 : ℕ) else 0) = 1

theorem matching_count : (choices.filter Matching).card = 2 := by decide

theorem neighbor_expand : neighborPoly =
    (∑ f ∈ choices, ∏ i, X (inr (f i))) * (∑ g ∈ choices, ∏ j, X (inl (g j))) := by
  have lr (a b : Fin 3) : (a,b) ∈ edges ↔ a ≠ b := by simp [edges]
  have rl (a b : Fin 3) : (a,b) ∈ edges ↔ b ≠ a := (lr a b).trans ne_comm
  unfold neighborPoly
  congr 1
  · simp only [lr, prod_univ_sum, choices]
  · simp only [rl, prod_univ_sum, choices]

theorem choice_coeff (f g : Fin 3 → Fin 3) :
    coeff squarefree ((∏ i, X (inr (f i))) * (∏ j, X (inl (g j))) : MvPolynomial Vertex ℝ) =
      (if Matching f then 1 else 0) * (if Matching g then 1 else 0) := by
  simp only [X, ← monomial_sum_one, monomial_mul, coeff_monomial]
  simp [Finsupp.ext_iff, Sum.forall, squarefree_apply,
    Finsupp.single_apply, Matching, mul_ite, and_comm, ← ite_and]

theorem neighbor_coeff : coeff squarefree neighborPoly = 4 := by
  rw [neighbor_expand, sum_mul, coeff_sum]
  simp only [mul_sum, coeff_sum, choice_coeff]
  simp only [← mul_sum, ← sum_mul]
  rw [sum_boole, matching_count]
  norm_num

/-- The weighted graph inequality holds on the positive orthant, while its
coefficientwise extension already fails for the all-ones exponent. -/
theorem counterexample :
    (∀ x y : Fin 3 → ℝ, (∀ i, 0 < x i) → (∀ j, 0 < y j) →
      eval (Sum.elim x y) treePoly ≤ eval (Sum.elim x y) neighborPoly) ∧
    coeff squarefree treePoly = 6 ∧ coeff squarefree neighborPoly = 4 ∧
    ¬ ∀ d, coeff d treePoly ≤ coeff d neighborPoly := by
  refine ⟨?_, tree_coeff, neighbor_coeff, ?_⟩
  · intro x y hx hy
    rw [eval_treePoly, eval_neighborPoly]
    exact (graph_ferrers hx hy edges).1
  · intro h
    have bad := h squarefree
    norm_num [tree_coeff, neighbor_coeff] at bad

end Ferrers.Bipartite.SixCycle
