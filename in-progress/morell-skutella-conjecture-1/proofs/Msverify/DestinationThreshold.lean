/- The count classification using the single example presented in the article. -/
import Msverify.Counterexample.SharperFour
import Msverify.Counterexample.Padding
import Msverify.K3.Independent.StrictLead
import Msverify.K3.Independent.RankThree

namespace Msverify.DestinationThreshold

theorem four : C1.CounterexampleAt 4 := by
  obtain ⟨V,A,fv,fa,ev,ea,u,v,s,t,x,h1,h2,h3,h4,_,_,h5,h6,_⟩ := Sharper.witness
  exact ⟨V,A,fv,fa,ev,ea,u,v,s,t,Sharper.demand,x,h1,h2,h3,h4,h5,h6⟩

theorem weak (k : ℕ) [NeZero k] : C1.At k ↔ k ≤ 3 := by
  constructor
  · intro valid
    by_contra! h
    exact (C1.counterexampleAt_iff k).mp (four.mono (by omega)) valid
  · intro h
    exact C1.At.of_le (m := 3) K3.LastEvent.three h

theorem failure (k : ℕ) [NeZero k] : C1.CounterexampleAt k ↔ 4 ≤ k := by
  rw [C1.counterexampleAt_iff, weak]
  omega

theorem strict (k : ℕ) [NeZero k] : K3.Lead.UniqueStrict k ↔ k ≤ 3 :=
  (K3.Lead.equivalence k).trans (weak k)

end Msverify.DestinationThreshold
