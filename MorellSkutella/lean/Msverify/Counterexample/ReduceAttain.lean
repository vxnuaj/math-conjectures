/- Exact discrepancy on the thirteen-destination graph and first-failure bound. -/
import Msverify.Counterexample.Reduce
import Msverify.Counterexample.Threshold

namespace Msverify.Reduce

open Node BLRT.Kind Fork Letter C1

def witness : Routes
  | .inl (i,b) => by
    refine ⟨[side i b start,side i b short],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [side,tail,head,outer]
  | .inr (.inl i) => by
    refine ⟨[side i true start,side i true stem,side i true cross,side i true middle],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,mid]
  | .inr (.inr (.inl A)) => by
    refine ⟨[trunk rest,trunk dbeac,trunk beacIn,trunk beac,trunk eac,trunk ac,leaf A false],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr (.inl B)) => by
    refine ⟨[trunk ab,leaf B true],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr (.inl C)) => by
    refine ⟨[trunk rest,trunk cde,leaf C true],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr (.inl D)) => by
    refine ⟨[trunk rest,trunk dbeac,leaf D false],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr (.inl E)) => by
    refine ⟨[trunk rest,trunk cde,trunk deIn,trunk de,leaf E true],?_,?_,?_,?_,?_,?_⟩ <;>
      simp [trunk,leaf,tail,head,parent,owner,big]
  | .inr (.inr (.inr i)) => by
    refine ⟨[side i false start,side i false stem,side i false visit,last i],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,last,tail,head,center]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem attain (e : Arc) : |load witness e - x e| ≤ 138 := by
  rcases e with ⟨i,b,k⟩|u|⟨j,b⟩|b|i
  all_goals simp [load,routingLoad,Fintype.sum_sum_type,Fintype.sum_prod_type,letter_sum,
    demand,witness,DirectedPath.flow,arcListFlow,side,trunk,leaf,last,mul_ite]
  all_goals try cases k
  all_goals try cases b
  all_goals try cases i
  all_goals try cases u
  all_goals try cases j
  all_goals simp [x,abs_le,branchLoad,leafLoad] <;> norm_num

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

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 13 :=
  ⟨C1.bounds.1,(failure_iff_ge 13).mp thirteen⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 13 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (thirteen.mono hn)

end Msverify.Reduce
