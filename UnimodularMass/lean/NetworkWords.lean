import NetworkCuts
/-! A word records each chord at its tail, and a single balancing entry
at each recipient. Its label totals are zero. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Network
open Laminar Hierarchy
variable {v c : ℕ} {K : Type} [DecidableEq K] [Fintype K]
namespace Graph
variable (G : Graph v c K) {x : Vec (v+c)} {y z : Fin c ⊕ K → ℤ}

def tag : Fin c ⊕ K → K := Sum.elim G.label id

def located : Fin c ⊕ K → Fin (v+1) := Sum.elim G.tail G.dest

def word (x : Vec (v+c)) : Fin c ⊕ K → ℤ :=
  Sum.elim (chord x) (fun k => -Hierarchy.read (chord x) (byLabel G.label k))

theorem readSum (y : Fin c ⊕ K → ℤ) (k : K) :
    Hierarchy.read y (byLabel G.tag k) =
      Hierarchy.read (fun a => y (Sum.inl a)) (byLabel G.label k) + y (Sum.inr k) := by
  simp only [Hierarchy.read,byLabel,sum_filter,Fintype.sum_sum_type]
  congr 1
  change (∑ i : K, if i = k then y (.inr i) else 0) = y (.inr k)
  rw [sum_ite_eq',if_pos (mem_univ _)]

theorem law (x : Vec (v+c)) : neutral G.tag (G.word x) := by
  intro k
  rw [G.readSum]
  exact add_neg_cancel _

theorem unique (hy : neutral G.tag y) (hz : neutral G.tag z)
    (e : ∀ a, y (Sum.inl a) = z (Sum.inl a)) : y = z := by
  funext i
  rcases i with a|k
  · exact e a
  have h := (hy k).trans (hz k).symm
  rw [G.readSum,G.readSum,funext e] at h
  exact add_left_cancel h

def degree (k : K) := (byLabel G.label k).card + 1

theorem size (k : K) : (byLabel G.tag k).card = G.degree k := by
  have h {J : Type} (s : Finset J) : s.card = ∑ _ ∈ s, 1 := by simp
  rw [degree,h (byLabel G.tag k),h (byLabel G.label k)]
  simp only [byLabel,sum_filter,Fintype.sum_sum_type]
  congr 1
  change (∑ i : K, if i = k then 1 else 0) = 1
  rw [sum_ite_eq',if_pos (mem_univ _)]

theorem sized : Hierarchy.sized G.tag G.degree := fun k => (G.size k).le

end Graph
end Mass.Network
