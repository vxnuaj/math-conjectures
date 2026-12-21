import Signed.Boxes
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The Hamming graph itself, its distance, and its intervals. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Article
variable {I : Type} [Fintype I] {V : I → Type} [∀ i, DecidableEq (V i)]

def gridGraph (V : I → Type) [∀ i, DecidableEq (V i)] : SimpleGraph (Point V) where
  Adj x y := hammingDist x y = 1
  symm := by constructor;intro x y;rw [hammingDist_comm];exact id
  loopless := by constructor;intro x; simp

theorem walk_lower {x y : Point V} (p : (gridGraph V).Walk x y) :
    hammingDist x y ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    change hammingDist x z = 1 at h
    simpa [h,add_comm] using (hammingDist_triangle x z y).trans (Nat.add_le_add_left ih _)

variable [DecidableEq I]

theorem shortest (x y : Point V) : ∃ p : (gridGraph V).Walk x y, p.length = hammingDist x y := by
  generalize hg : hammingDist x y = n
  induction n generalizing x with
  | zero =>
    obtain rfl := hammingDist_eq_zero.mp hg
    exact ⟨.nil,rfl⟩
  | succ n ih =>
    have ne : x ≠ y := hammingDist_ne_zero.mp (by omega)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    let z := update x i (y i)
    have hx : (gridGraph V).Adj x z := by
      have h : (univ.filter (fun j => x j ≠ z j)) = {i} := by
        ext j
        by_cases eq : j = i
        · subst j;simp [z,hi]
        simp [z,eq]
      change hammingDist x z = 1
      rw [hammingDist,h,card_singleton]
    have hz : hammingDist z y = n := by
      have h : (univ.filter (fun j => z j ≠ y j)) = (univ.filter (fun j => x j ≠ y j)).erase i := by
        ext j
        by_cases eq : j = i
        · subst j;simp [z]
        simp [z,eq]
      have hi' : i ∈ univ.filter (fun j => x j ≠ y j) := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [hammingDist,h,card_erase_of_mem hi']
      exact congrArg (· - 1) hg
    obtain ⟨p,hp⟩ := ih z hz
    exact ⟨p.cons hx,by simp [hp]⟩

theorem graph_distance (x y : Point V) : (gridGraph V).dist x y = hammingDist x y := by
  obtain ⟨p,hp⟩ := shortest x y
  obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm ((SimpleGraph.dist_le p).trans_eq hp) ((walk_lower q).trans_eq hq)

theorem interval_iff (x y z : Point V) :
    (gridGraph V).dist x y = (gridGraph V).dist x z + (gridGraph V).dist z y ↔
    ∀ i, z i ∈ Signed.box x y i := by
  simp only [graph_distance,hammingDist,card_filter,← sum_add_distrib]
  have bit (i : I) : (if x i ≠ y i then 1 else 0 : ℕ) ≤
      (if x i ≠ z i then 1 else 0) + (if z i ≠ y i then 1 else 0) := by
    split_ifs <;> grind
  rw [sum_eq_sum_iff_of_le (fun i _ => bit i)]
  simp only [Signed.box,mem_insert,mem_singleton,mem_univ,forall_true_left]
  refine forall_congr' fun i => ?_
  split_ifs <;> grind

theorem on_geodesic (x y z : Point V) :
    (∃ p : (gridGraph V).Walk x y, p.IsPath ∧ p.length = (gridGraph V).dist x y ∧ z ∈ p.support) ↔
    ∀ i, z i ∈ Signed.box x y i := by
  rw [← interval_iff]
  constructor
  · rintro ⟨p,_,len,h⟩
    obtain ⟨q,r,rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp h
    rw [SimpleGraph.Walk.length_append] at len
    simp only [graph_distance] at len ⊢
    exact le_antisymm (hammingDist_triangle x z y)
      ((Nat.add_le_add (walk_lower q) (walk_lower r)).trans_eq len)
  intro h
  obtain ⟨q,hq⟩ := shortest x z
  obtain ⟨r,hr⟩ := shortest z y
  have he : (q.append r).length = (gridGraph V).dist x y := by
    rw [h,SimpleGraph.Walk.length_append,hq,hr,graph_distance,graph_distance]
  exact ⟨_,(q.append r).isPath_of_length_eq_dist he,he,
    SimpleGraph.Walk.mem_support_iff_exists_append.mpr ⟨q,r,rfl⟩⟩

/-- Isometry with paths in the family and distances in the whole graph. -/
def Isometric (S : Rel V) :=
  ∀ x y, S x → S y → ∃ p : (gridGraph V).Walk x y, p.IsPath ∧
    p.length = (gridGraph V).dist x y ∧ ∀ z ∈ p.support, S z

end Ferrers.Article
