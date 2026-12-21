/- Exact discrepancy on the twelve-destination graph and first-failure bound. -/
import Msverify.Counterexample.Twelve
import Msverify.Counterexample.Threshold

namespace Msverify.Twelve

open Node Place Step House Reduce.Fork Reduce.Letter C1
open Reduce (owner letter_sum)

def witness : Routes
  | .inl (i,a) => by
    refine ⟨[side i sV,side i VA],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,privateSink]
  | .inl (i,c) => by
    refine ⟨[side i sV,side i VU,side i UT,side i TR,side i RP,side i PC],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,privateSink]
  | .inl (i,d) => by
    refine ⟨[side i sV,side i VU,side i UT,side i TD],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,privateSink]
  | .inr (.inl A) => by
    refine ⟨[trunk ab,leaf A true],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inl B) => by
    refine ⟨[trunk rest,trunk dbeac,trunk beacIn,trunk beac,leaf B false],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inl C) => by
    refine ⟨[trunk rest,trunk dbeac,trunk beacIn,trunk beac,trunk eac,trunk ac,leaf C false],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inl D) => by
    refine ⟨[trunk rest,trunk cde,trunk deIn,trunk de,leaf D true],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inl E) => by
    refine ⟨[trunk rest,trunk cde,trunk deIn,trunk de,leaf E true],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr ()) => by
    refine ⟨[side false sV,side false VU,side false UH],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,center]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem attain (e : Arc) : |load witness e - x e| ≤ 138 := by
  rcases e with ⟨i,k⟩|u|⟨j,b⟩|b
  all_goals simp [load,routingLoad,Fintype.sum_sum_type,Fintype.sum_prod_type,letter_sum,house_sum,
    demand,witness,DirectedPath.flow,arcListFlow,side,trunk,leaf,mul_ite]
  all_goals try cases k
  all_goals try cases b
  all_goals try cases i
  all_goals try cases u
  all_goals try cases j
  all_goals simp [x,abs_le,branchLoad,Reduce.leafLoad]
  all_goals norm_num

theorem exact_error :
    (∀ p : Routing tail head source (sink ∘ labels),
      ∃ e, 138 ≤ |routingLoad tail head (demand ∘ labels) p e - x e|) ∧
    (∃ p : Routing tail head source (sink ∘ labels),
      ∀ e, |routingLoad tail head (demand ∘ labels) p e - x e| ≤ 138) := by
  refine ⟨discrepancy,fun i => witness (labels i),fun e => ?_⟩
  have he : routingLoad tail head (demand ∘ labels) (terminal := sink ∘ labels)
      (fun i => witness (labels i)) e = load witness e :=
    Equiv.sum_comp labels (fun j => demand j * ((witness j).flow e : ℝ))
  rw [he]
  exact attain e

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 12 :=
  ⟨C1.bounds.1,(failure_iff_ge 12).mp twelve⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 12 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (twelve.mono hn)

end Msverify.Twelve
