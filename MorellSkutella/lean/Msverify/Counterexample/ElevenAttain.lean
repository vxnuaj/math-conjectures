/- Exact discrepancy on the eleven-destination graph and first-failure bound. -/
import Msverify.Counterexample.Eleven
import Msverify.Counterexample.Threshold

namespace Msverify.Eleven

open Node Twelve.Place Twelve.Step Twelve.House Link Letter C1
open Twelve (house_sum)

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
    refine ⟨[link e40,link e33,link e30,link e24,link e19,link e10,link e9,link e6,link e1],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,big]
  | .inr (.inl B) => by
    refine ⟨[link e40,link e39,link e32,link e29,link e28,link e26,link e25,link e19,link e10,link e9,link e8,link e2],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,big]
  | .inr (.inl C) => by
    refine ⟨[link e40,link e39,link e32,link e29,link e23,link e18,link e17,link e15,link e4,link e3],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,big]
  | .inr (.inl D) => by
    refine ⟨[link e38,link e37,link e35,link e21,link e20],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [link,tail,head,big]
  | .inr (.inr ()) => by
    refine ⟨[side false sV,side false VU,side false UH],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,center]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem attain (e : Arc) : |load witness e - x e| ≤ 138 := by
  rcases e with ⟨i,k⟩|u
  all_goals simp [load,routingLoad,Fintype.sum_sum_type,Fintype.sum_prod_type,letter_sum,house_sum,
    demand,witness,DirectedPath.flow,arcListFlow,side,link]
  all_goals try cases k
  all_goals try cases i
  all_goals try cases u
  all_goals simp [x,abs_le]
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

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 11 :=
  ⟨C1.bounds.1,(failure_iff_ge 11).mp eleven⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 11 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (eleven.mono hn)

end Msverify.Eleven
