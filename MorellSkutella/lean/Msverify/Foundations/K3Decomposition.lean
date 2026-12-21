/-
Bridge the aggregate and fixed-commodity formulations for three demands.
See K3Decomposition.md for the exact quantifiers and argument.
-/
import Msverify.Question
import Msverify.Foundations.RealDecomposition

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- The fixed commodity data are available for every aggregate input.
The converse only uses the commodity balance equations. -/
theorem K3Instance.fractional_iff_exists_aggregate
    (K : K3Instance tail head) (x : A → ℝ) :
    FractionalMultiflow tail head K.source K.terminal K.demand x ↔
    ∃ X : K3FractionalFlow tail head K, X.aggregate = x := by
  constructor
  · intro hx
    obtain ⟨g, hg, hsum⟩ := hx.exists_pathDecomposition tail head K.dag
      K.terminal_ne_source (fun i => (K.demand_pos i).le)
    let X : K3FractionalFlow tail head K :=
      { commodity := g
        nonneg := fun i => (hg i).flow_nonneg tail head
        divergence := fun i => ((hg i).realSTFlow tail head).2 }
    exact ⟨X, funext hsum⟩
  · rintro ⟨X, rfl⟩
    exact X.isFractional tail head

/-- Decompose the particular commodity flows provided by the user of a
K3 lemma without replacing them by another split of the same aggregate. -/
theorem K3FractionalFlow.pathDecomposition
    {K : K3Instance tail head} (X : K3FractionalFlow tail head K) (i : Commodity3) :
    PathDecomposition tail head K.source (K.terminal i) (K.demand i)
      (X.commodity i) := by
  have hf : RealSTFlow tail head K.source (K.terminal i) (K.demand i)
      (X.commodity i) := ⟨X.nonneg i, X.divergence i⟩
  exact hf.pathDecomposition tail head K.dag (K.terminal_ne_source i) (K.demand_pos i).le

/-- Universal quantification over decompositions is equivalent to the
sorted aggregate target for the discrepancy conclusion. Intermediate
carrier or window requirements do not occur in this equivalence. -/
theorem C1.sortedAt_three_iff_finalGood :
    C1.SortedAt 3 ↔
    ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V) (K : K3Instance tail head) (X : K3FractionalFlow tail head K),
      ∃ route : Routing tail head K.source K.terminal, FinalGood tail head X route := by
  constructor
  · intro h V A fv fa ev ea tail head K X
    have hs : Antitone K.demand := by
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      fin_cases i
      · exact K.demand_order₁₂
      · exact K.demand_order₂₃
    exact h V A tail head K.source K.terminal K.demand X.aggregate K.dag
      K.terminal_ne_source K.demand_pos hs (X.isFractional tail head)
  · intro h V A fv fa ev ea tail head s t d x hdag hne hd hs hx
    let K : K3Instance tail head :=
      { source := s
        terminal := t
        demand := d
        dag := hdag
        terminal_ne_source := hne
        demand_pos := hd
        demand_order₁₂ := hs (by decide)
        demand_order₂₃ := hs (by decide) }
    obtain ⟨X, hX⟩ := (K.fractional_iff_exists_aggregate tail head x).mp hx
    rw [← hX]
    exact h V A tail head K X

/-- Transfer a universal fixed-commodity discrepancy result to the
three-demand question stated in terms of equation (1). -/
theorem C1.threeDemands_of_finalGood
    (h : ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
      (tail head : A → V) (K : K3Instance tail head) (X : K3FractionalFlow tail head K),
      ∃ route : Routing tail head K.source K.terminal, FinalGood tail head X route) :
    C1.ThreeDemands :=
  C1.at_of_sorted (C1.sortedAt_three_iff_finalGood.mpr h)

end Msverify
