import ForkMerge

/-! The two-terminal recursion of the subtree polynomials. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}

variable {R : Type} [CommSemiring R]

def eval (z : I → ℝ) (U : Finset I) (F : Finset (Fork I)) (x : I → R) (b : ℤ) :=
  ∑ X ∈ paths z U F b, ∏ i ∈ X, x i

def merge (c : ℤ) (l r : ℤ → R) (b : ℤ) :=
  ∑ p ∈ below c b, l p.1 * r p.2

theorem evalLeaf (z : I → ℝ) (i : I) (x : I → R) :
    eval z {i} ∅ x 0 = 1 ∧ eval z {i} ∅ x 1 = x i := by
  simp [eval,tipZero,tipOne]

theorem evalJoin (s : Tree U F) (t : Tree V G) (d : Disjoint U V)
    (z : I → ℝ) (x : I → R) : eval z (U ∪ V) (join U V F G) x =
      merge (carry z U V) (eval z U F x) (eval z V G x) := by
  funext b
  rw [eval,merge,← sum_fiberwise_of_maps_to (g := halves z U V)
    (t := below (carry z U V) b) (fun _ h => splits d h)]
  refine sum_congr rfl fun p hp => ?_
  rw [eval,eval,sum_mul_sum,← sum_product']
  symm
  refine sum_bij' (fun q _ => q.1 ∪ q.2) (fun X _ => (X ∩ U,X ∩ V)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_filter.mpr (rejoin s t d hp (mem_product.mp hq).1 (mem_product.mp hq).2)
  · intro X hX
    exact splitsMem s t (mem_filter.mp hX).1 (mem_filter.mp hX).2
  · intro q hq
    exact takeBack d (mem_paths.mp (mem_product.mp hq).1).1 (mem_paths.mp (mem_product.mp hq).2).1
  · intro X hX
    have hx := (mem_paths.mp (mem_filter.mp hX).1).1
    rw [← inter_union_distrib_left,inter_eq_left.mpr hx]
  · intro q hq
    exact (prod_union (d.mono (mem_paths.mp (mem_product.mp hq).1).1
      (mem_paths.mp (mem_product.mp hq).2).1)).symm

theorem mergeZero (l r : ℤ → R) : merge 0 l r 0 = l 0 * r 0 ∧
    merge 0 l r 1 = l 1 * r 0 + l 0 * r 1 := by
  have a : below 0 0 = {(0,0)} := by decide
  have b : below 0 1 = {(1,0),(0,1)} := by decide
  simp [merge,a,b]

theorem mergeOne (l r : ℤ → R) : merge 1 l r 0 = l 1 * r 0 + l 0 * r 1 ∧
    merge 1 l r 1 = l 1 * r 1 := by
  have a : below 1 0 = {(1,0),(0,1)} := by decide
  have b : below 1 1 = {(1,1)} := by decide
  simp [merge,a,b]

theorem positive (t : Tree U F) (z : I → ℝ) {x : I → ℝ} (h : ∀ i, 0 < x i) :
    0 < eval z U F x 0 ∧ 0 < eval z U F x 1 := by
  induction t with
  | leaf i => rw [(evalLeaf z i x).1,(evalLeaf z i x).2]; exact ⟨one_pos,h i⟩
  | branch a b d l r =>
    rw [evalJoin a b d]
    rcases binary.mp (carryTwo d z) with e|e
    · rw [e,(mergeZero _ _).1,(mergeZero _ _).2]
      exact ⟨mul_pos l.1 r.1,add_pos (mul_pos l.2 r.1) (mul_pos l.1 r.2)⟩
    rw [e,(mergeOne _ _).1,(mergeOne _ _).2]
    exact ⟨add_pos (mul_pos l.2 r.1) (mul_pos l.1 r.2),mul_pos l.2 r.2⟩

end Mass.Hierarchy
