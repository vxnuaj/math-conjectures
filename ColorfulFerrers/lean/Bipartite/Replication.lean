import Bipartite.Cofactor
import Bipartite.Eliminate
import Bipartite.Twins

/-! The ordinary tree count after replacing each vertex by a positive
    integer number of twins. Delete one particular clone before eliminating
    the repeated rows. The remaining multiplicities differ from the
    original weights by one in a single column. -/

noncomputable section
open Finset Matrix Sum
namespace Ferrers.Bipartite

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem reduced_multiplicity (r : A → ℕ) (s : B → ℕ) (t : Clones r ⊕ Clones s) (u : A ⊕ B) :
    (∑ i : Others t, if original i.val = u then (1 : ℝ) else 0) =
      Sum.elim (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) u -
        (if original t = u then 1 else 0) := by
  have h := clone_sum r s (fun v => if v = u then 1 else 0)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ t] at h
  have e : Sum.elim (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) u =
      ((Sum.elim r s u : ℕ) : ℝ) := by cases u <;> rfl
  rw [e, eq_sub_iff_add_eq, add_comm]
  simpa [ite_mul] using h

theorem reduced_product (r : A → ℕ) (s : B → ℕ) (t : Clones r ⊕ Clones s)
    (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) (f : A ⊕ B → ℝ) :
    (∏ i : Others t, f (original i.val)) * f (original t) =
      (∏ v, f v) * (∏ v, f v ^ (Sum.elim r s v - 1)) := by
  have h := clone_prod r s f
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ t] at h
  rw [mul_comm,h,← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have hv : 0 < Sum.elim r s v := by cases v; apply hr; apply hs
  rw [← pow_succ', Nat.sub_add_cancel hv]

variable [Nonempty A] [Nonempty B]

theorem adjusted_cofactor (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) (u : A ⊕ B)
    (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b) :
    (diagonal (neighborMass x y E) - adjacency E *
      diagonal (fun v => Sum.elim x y v - if u = v then 1 else 0)).det =
        neighborMass x y E u * poly x y E := by
  have hz : 0 < Sum.elim x y u := by cases u; apply hx; apply hy
  apply mul_left_cancel₀ hz.ne'
  rw [adjusted_det _ _ _ _ (scaled_singular x y E u),
    show cofactor u (diagonal (neighborMass x y E) - adjacency E * diagonal (Sum.elim x y)) =
      _ from scaled_cofactor x y E u hx hy]
  ring

theorem replication_connected (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B))
    (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) (hc : (graph E).Connected) :
    (count (replicate r s E) : ℝ) =
      poly (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) E *
        (∏ v, neighborMass (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) E v ^
          (Sum.elim r s v - 1)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  haveI : Nonempty (Clones r) := ⟨⟨a,⟨0,hr a⟩⟩⟩
  haveI : Nonempty (Clones s) := ⟨⟨b,⟨0,hs b⟩⟩⟩
  let t : Clones r ⊕ Clones s := inl ⟨a,⟨0,hr a⟩⟩
  let f : Others t → A ⊕ B := fun i => original i.val
  let x := fun a => (r a : ℝ)
  let y := fun b => (s b : ℝ)
  let h := neighborMass x y E
  have hx (i) : 0 < x i := Nat.cast_pos.mpr (hr i)
  have hy (j) : 0 < y j := Nat.cast_pos.mpr (hs j)
  have hp (v : A ⊕ B) : h v ≠ 0 := (neighbor_pos hc hx hy v).ne'
  have ht : (count (replicate r s E) : ℝ) =
      (diagonal (h ∘ f) - (adjacency E).submatrix f f).det := by
    rw [← treeSum_one, ← tree_cofactor _ _ _ t, cofactor, replicated_laplacian,
      submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  apply mul_left_cancel₀ (prod_ne_zero_iff.mpr (fun i _ => hp i) : (∏ i, h i) ≠ 0)
  rw [ht,eliminate_twins f (adjacency E) h _ hp (reduced_multiplicity r s t),
    adjusted_cofactor x y E _ hx hy]
  change (∏ i : Others t, h (original i.val)) * (h (original t) * poly x y E) = _
  rw [← mul_assoc, reduced_product r s t hr hs h]
  unfold h x y
  ring

/-- Replication counts ordinary spanning trees, including in the disconnected case. -/
theorem replication (r : A → ℕ) (s : B → ℕ) (E : Finset (A × B))
    (hr : ∀ a, 0 < r a) (hs : ∀ b, 0 < s b) :
    (count (replicate r s E) : ℝ) =
      poly (fun a => (r a : ℝ)) (fun b => (s b : ℝ)) E *
        ((∏ a, leftMass (fun b => (s b : ℝ)) E a ^ (r a - 1)) *
          ∏ b, rightMass (fun a => (r a : ℝ)) E b ^ (s b - 1)) := by
  by_cases hc : (graph E).Connected
  · rw [replication_connected r s E hr hs hc, Fintype.prod_sum_type]
    rfl
  · have hd := mt (connected_original r s E hr hs) hc
    rw [count_zero hd, poly_zero hc, Nat.cast_zero, zero_mul]

end Ferrers.Bipartite
