import Bipartite.Laplacian

/-! Each clone has the same neighbors as its siblings. The total weight
    of its original neighbors is its degree in the enlarged graph. -/

noncomputable section
open Finset Matrix Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem neighbor_sum (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (v : A ⊕ B) :
    neighborMass x y E v = ∑ u, adjacency E v u * Sum.elim x y u := by
  have ll (a c : A) : ¬ (graph E).Adj (inl a) (inl c) := id
  have rr (b d : B) : ¬ (graph E).Adj (inr b) (inr d) := id
  have lr (a : A) (b : B) : (graph E).Adj (inl a) (inr b) ↔ (a,b) ∈ E := Iff.rfl
  have rl (b : B) (a : A) : (graph E).Adj (inr b) (inl a) ↔ (a,b) ∈ E := Iff.rfl
  cases v <;>
    simp [Fintype.sum_sum_type, adjacency, ll, rr, lr, rl, neighborMass, leftMass, rightMass,
      sum_filter, ite_mul]

theorem scaled_singular (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (v : A ⊕ B) :
    (scaledLap x y E).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h v), ?_⟩
  funext u
  simp [scaledLap,Matrix.mulVec,dotProduct,sum_sub_distrib,diagonal_apply,neighbor_sum]

theorem neighbor_pos [Nonempty A] [Nonempty B] {E : Finset (A × B)} (h : (graph E).Connected)
    {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b) (v : A ⊕ B) :
    0 < neighborMass x y E v := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  haveI : Nontrivial (A ⊕ B) := ⟨inl a,inr b,by simp⟩
  obtain ⟨u,hu⟩ := ((graph E).degree_pos_iff_exists_adj v).mp
    (h.preconnected.degree_pos_of_nontrivial v)
  have hz (w : A ⊕ B) : 0 < Sum.elim x y w := by cases w; apply hx; apply hy
  rw [neighbor_sum]
  apply sum_pos'
  · intro w _
    exact mul_nonneg (by simp [adjacency]; split <;> simp) (hz w).le
  · exact ⟨u,mem_univ _,by simpa [adjacency, hu] using hz u⟩

variable (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B))

theorem adjacency_replicate (i j : Clones r ⊕ Clones s) :
    (graph (replicate r s E)).Adj i j ↔ (graph E).Adj (original i) (original j) := by
  rcases i with a|b <;> rcases j with c|d
  · exact Iff.rfl
  · exact mem_replicate
  · exact mem_replicate
  · exact Iff.rfl

theorem connected_original (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b)
    (h : (graph (replicate r s E)).Connected) : (graph E).Connected := by
  refine h.map ⟨original, ?_⟩ ?_
  · intro i j
    exact (adjacency_replicate r s E i j).mp
  · rintro (a|b)
    · exact ⟨inl ⟨a,⟨0,hr a⟩⟩, rfl⟩
    · exact ⟨inr ⟨b,⟨0,hs b⟩⟩, rfl⟩

omit [DecidableEq A] [DecidableEq B] in
theorem clone_sum (f : A ⊕ B → ℝ) :
    (∑ i : Clones r ⊕ Clones s, f (original i)) =
      ∑ u, f u * ((Sum.elim r s u : ℕ) : ℝ) := by
  simp [Fintype.sum_sum_type, Clones, Fintype.sum_sigma, original, mul_comm]

omit [DecidableEq A] [DecidableEq B] in
theorem clone_prod (f : A ⊕ B → ℝ) :
    (∏ i : Clones r ⊕ Clones s, f (original i)) = ∏ u, f u ^ Sum.elim r s u := by
  simp [Fintype.prod_sum_type, Clones, Fintype.prod_sigma, original]

theorem neighbor_replicate (i : Clones r ⊕ Clones s) :
    neighborMass (fun _ => 1) (fun _ => 1) (replicate r s E) i =
      neighborMass (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) E (original i) := by
  have he : (Sum.elim (fun (_ : Clones r) => (1 : ℝ)) (fun (_ : Clones s) => 1)) =
      fun _ => 1 := by funext j; cases j <;> rfl
  have hc : (Sum.elim (fun a => (r a : ℝ)) (fun b => (s b : ℝ))) =
      fun u => ((Sum.elim r s u : ℕ) : ℝ) := by funext u; cases u <;> rfl
  rw [neighbor_sum, neighbor_sum, he, hc, ← clone_sum r s (adjacency E (original i))]
  simp [adjacency, adjacency_replicate]

theorem replicated_laplacian :
    laplacian (fun _ => 1) (fun _ => 1) (replicate r s E) =
      diagonal (neighborMass (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) E ∘ original) -
        (adjacency E).submatrix original original := by
  have he : (Sum.elim (fun (_ : Clones r) => (1 : ℝ)) (fun (_ : Clones s) => 1)) =
      fun _ => 1 := by funext j; cases j <;> rfl
  ext i j
  simp [laplacian, scaledLap, he, adjacency, adjacency_replicate, diagonal_apply,
    neighbor_replicate]

end Ferrers.Bipartite
