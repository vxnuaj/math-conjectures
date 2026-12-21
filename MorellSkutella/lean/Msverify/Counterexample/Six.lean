/- Every unrestricted routing induces a rejected local assignment. -/
import Msverify.Counterexample.SixLarge
import Msverify.Counterexample.SixSmall

namespace Msverify.Six
open C1

theorem discrepancy (p : Routes) : ∃ a, 540 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  rcases center p with e|e
  · exact Large.contradiction _ (Large.extract p h e)
  exact Small.contradiction _ (Small.extract p h e)

theorem maximum : largest demand = 539 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    unfold demand qty
    split_ifs <;> norm_num
  rw [show (539:ℝ) = demand 0 by norm_num [demand,show qty 0 = 539 by decide]]
  exact Finset.le_sup' demand (Finset.mem_univ _)

theorem failure : Fails tail head source sink demand x := by
  intro r
  obtain ⟨a,ha⟩ := discrepancy r
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! hh
  have hg : (539 : ℝ) < 540 := by norm_num
  exact (not_le.mpr (hg.trans_le ha)) (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem six : CounterexampleAt 6 := by
  have hd (i) : 0 < demand i := by
    unfold demand qty
    split_ifs <;> norm_num
  exact ⟨Node,Arc,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink,demand,x,acyclic,distinct,off,hd,equation,failure⟩

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 6 :=
  ⟨C1.bounds.1,(failure_iff_ge 6).mp six⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 6 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (six.mono hn)

end Msverify.Six
