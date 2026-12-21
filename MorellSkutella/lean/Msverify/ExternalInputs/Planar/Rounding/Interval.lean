/-
Real weighted partition selection for circular intervals, allowing
whole-class changes. Traub, Vargas Koch and Zenklusen,
arXiv:2308.02651v1, Theorem 2.10 and Definitions 2.12–2.13.
-/
import Msverify.ExternalInputs.Planar.Rounding.Prefix

namespace Msverify.Planar

open Finset Rounding

variable {J I : Type*} [Fintype J] [LinearOrder J] [Fintype I] [DecidableEq I]
variable {label : J → I} {w : J → ℝ} {d : I → ℝ} {D : ℝ}

private theorem interval_bound {f : J → ℝ} (hD : 0 ≤ D)
    (h : ∀ T, Prefix T → |∑ k ∈ T, f k| ≤ D / 2)
    (S : Finset J) (hS : Set.OrdConnected (S : Set J)) :
    |∑ k ∈ S, f k| ≤ D := by
  rcases eq_empty_or_nonempty S with he | ne
  · rwa [he, sum_empty, abs_zero]
  let a := S.min' ne
  let b := S.max' ne
  let A := univ.filter (· < a)
  let B := univ.filter (· ≤ b)
  have hA : Prefix A := fun x _ hy hxy =>
    mem_filter.mpr ⟨mem_univ x, lt_of_le_of_lt hxy (mem_filter.mp hy).2⟩
  have hB : Prefix B := fun x _ hy hxy =>
    mem_filter.mpr ⟨mem_univ x, hxy.trans (mem_filter.mp hy).2⟩
  have hab : a ≤ b := S.le_max' a (S.min'_mem ne)
  have sub : A ⊆ B := fun x hx =>
    mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.le.trans hab⟩
  have e : S = B \ A := by
    ext x
    simp only [B, A, mem_sdiff, mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun hx => ⟨S.le_max' x hx, S.min'_le x hx⟩,
      fun hx => hS.out (S.min'_mem ne) (S.max'_mem ne) ⟨hx.2, hx.1⟩⟩
  rw [e, sum_sdiff_eq_sub sub]
  exact (abs_sub _ _).trans ((add_le_add (h B hB) (h A hA)).trans_eq (add_halves D))

theorem circular_bound {f : J → ℝ} (hD : 0 ≤ D)
    (hz : ∑ k, f k = 0) (h : ∀ T, Prefix T → |∑ k ∈ T, f k| ≤ D / 2)
    (S : Finset J) (hS : Circular S) :
    |∑ k ∈ S, f k| ≤ D := by
  rcases hS with hS | hS
  · exact interval_bound hD h S hS
  · have e := sum_add_sum_compl S f
    rw [hz] at e
    rw [eq_neg_of_add_eq_zero_left e, abs_neg]
    exact interval_bound hD h Sᶜ (by rwa [coe_compl])

/-- One representative per label, simultaneous bound for all circular
intervals and all their variants obtained by whole-class changes. -/
theorem weighted_partition
    (hn : NonInterleaving label) (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ i, 0 < d i) (hm : ∀ i, ∑ k with label k = i, w k = d i)
    (hD : 0 ≤ D) (hd : ∀ i, d i ≤ D) :
    ∃ r : I → J, (∀ i, label (r i) = i) ∧
      ∀ S T, Circular T → UpToBlocks label S T →
        |(∑ k ∈ S, w k) - ∑ i, (if r i ∈ S then d i else 0)| ≤ D := by
  obtain ⟨r, hr, hpre⟩ := exists_prefix hn hw hp hm hD hd
  have hz := sum_class_zero label w d r hr hm
  have total : ∑ k, delta label w d r k = 0 := by
    rw [← sum_fiberwise univ label]
    exact sum_eq_zero (fun i _ => hz i)
  refine ⟨r, hr, fun S T hT hst => ?_⟩
  rw [← sum_delta label w d r hr, sum_blocks label _ hz hst]
  exact circular_bound hD total hpre T hT

end Msverify.Planar
