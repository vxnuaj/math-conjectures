/- Consequences for ordered systems and the premise of cost transfer. -/
import Msverify.Counterexample.Padding
import Msverify.EstablishedBounds.SpliceDAG
import Msverify.EstablishedBounds.CostQuestion
import Msverify.ExternalInputs.CostTransfer

namespace Msverify.BLRT
open EstablishedBounds.Splice

theorem not_abstract : ¬ AbstractConjecture :=
  fun h => refutation (abstractConjecture_iff_conjectureOne.mp h)

theorem not_graph : ¬ GraphConjecture :=
  fun h => refutation (graphConjecture_implies_conjectureOne h)

theorem not_distinct : ¬ DistinctGraphConjecture :=
  fun h => not_abstract (distinctGraphConjecture_implies_abstractConjecture h)

theorem not_cost : ¬ CostQuestion.ConjectureTwo :=
  fun h => refutation (CostQuestion.consequences h).2

theorem not_mixture : ¬ CostQuestion.Mixture :=
  fun h => not_cost (CostQuestion.equivalence.mp h)

/-- All three statements use a common demand vector. -/
theorem bad_demands {n : ℕ} [NeZero n] (h : 17 ≤ n) :
    ∃ (d : Fin n → ℝ), (∀ i, 0 < d i) ∧
      ¬ CostTransfer.Rounds d (C1.largest d) ∧
      ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E)
        (S : OrderedPathSystem E (Fin n)) (w : ∀ i, S.Route i → ℝ),
        FamilyWeights S.Route w ∧
        ¬ RouteFamilyRounding S.Route S.usesRoute d w (C1.largest d) := by
  obtain ⟨V,A,fv,fa,ev,ea,u,v,s,t,d,x,hg,hi,ht,hd,hx,hbad⟩ :=
    C1.counterexampleAt_of_seventeen_le h
  obtain ⟨S,w,hw,_,hr⟩ := ordered_failure u v s t d x hg hi ht hd hx hbad
  exact ⟨d,hd,fun H => C1.fails_iff.mp hbad (H V A u v s t x hg hi ht hx),
    A,fa,ea,S,w,hw,hr⟩

end Msverify.BLRT
