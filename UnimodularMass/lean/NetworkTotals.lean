import NetworkWords
/-! A subtree's word subtotal is the signed contribution of the chords
to the corresponding cut. The minus sign restores the tree coordinate. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]
namespace Graph
variable (G : Graph v c K) {x : Vec (v+c)} {y z : Fin c ⊕ K → ℤ}

abbrev branches (i : Fin v) := G.tree.below G.located i

theorem subtotal (hy : neutral G.tag y) (i : Fin v) :
    Hierarchy.read y (G.branches i) =
      ∑ a, (G.tree.crosses i (G.tail a) - G.tree.crosses i (G.dest (G.label a))) *
        y (Sum.inl a) := by
  have e (k : K) : y (Sum.inr k) = -∑ a ∈ byLabel G.label k, y (Sum.inl a) := by
    have h := hy k
    rw [G.readSum,Hierarchy.read] at h
    exact eq_neg_of_add_eq_zero_right h
  have g (k : K) : G.tree.crosses i (G.dest k) * y (Sum.inr k) =
      -∑ a ∈ byLabel G.label k, G.tree.crosses i (G.dest (G.label a)) * y (Sum.inl a) := by
    rw [e,mul_neg,mul_sum]
    congr 1
    exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
  have l : Hierarchy.read y (G.branches i) =
      ∑ a, G.tree.crosses i (G.located a) * y a := by
    rw [Hierarchy.read,branches,Rooted.below,sum_filter]
    simp [Rooted.crosses]
  rw [l,Fintype.sum_sum_type]
  change (∑ a, G.tree.crosses i (G.tail a) * y (Sum.inl a)) +
    (∑ k, G.tree.crosses i (G.dest k) * y (Sum.inr k)) = _
  simp_rw [g,sub_mul]
  rw [sum_neg_distrib,sum_sub_distrib,sub_eq_add_neg]
  congr 2
  exact sum_fiberwise univ G.label _

def sets : Fin (v+c) → Finset (Fin c ⊕ K) :=
  Fin.addCases G.branches (fun a => {Sum.inl a})

def negative (v c : ℕ) : Fin (v+c) → Bool :=
  Fin.addCases (fun _ => true) (fun _ => false)

theorem nestedSets : nested G.sets := by
  have s {J : Type} [DecidableEq J] (a : J) (S : Finset J) :
      {a} ⊆ S ∨ Disjoint {a} S := by
    simp only [singleton_subset_iff,disjoint_singleton_left]
    exact em _
  intro i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simpa only [sets,Fin.addCases_left] using G.tree.nestedBelow G.located i j
    | right a =>
      simp only [sets,Fin.addCases_left,Fin.addCases_right]
      exact Or.inr ((s _ _).imp_right (fun h => h.symm))
  | right a =>
    rw [sets,Fin.addCases_right]
    exact (s _ _).imp_right Or.inr

end Graph
end Mass.Network
