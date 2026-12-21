/- Exact discrepancy on the eight-destination graph and first-failure bound. -/
import Msverify.Counterexample.Cascade
import Msverify.Counterexample.Threshold

namespace Msverify.Cascade

open Node Label Nine.Link Edge C1

def witness : Routes
  | A => by
    refine ⟨[arm true e35,arm true e34,arm true e33,arm true e32,arm true e26,arm true e19,arm true e17,arm true e6,arm true e1,tip p21,tip p18,tip p9,tip p8,tip p7,tip p1],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tip,tail,head]
  | B => by
    refine ⟨[arm true e35,arm true e34,arm true e33,arm true e27,arm true e21,arm true e18,arm true e15,arm true e14,arm true e13,arm true e10,arm true e2,tip p23,tip p22,tip p18,tip p15,tip p14,tip p13,tip p10,tip p2],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tip,tail,head]
  | C => by
    refine ⟨[tip p19,tip p17,tip p16,tip p14,tip p4,tip p3],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [tip,tail,head]
  | D => by
    refine ⟨[arm true e35,arm true e24,arm true e23,arm true e22,arm true e18,arm true e9,arm true e8,arm true e5,arm true e3],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tail,head]
  | E => by
    refine ⟨[arm false e35,arm false e34,arm false e33,arm false e32,arm false e26,arm false e19,arm false e17,arm false e6,arm false e1],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tail,head]
  | F => by
    refine ⟨[arm false e35,arm false e34,arm false e12,arm false e10,arm false e2],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tail,head]
  | G => by
    refine ⟨[arm false e35,arm false e34,arm false e33,arm false e27,arm false e21,arm false e18,arm false e15,arm false e14,arm false e4,arm false e3],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tail,head]
  | H => by
    refine ⟨[arm false e30,arm false e29,arm false e28,arm false e21,arm false e18,arm false e9,arm false e0],
      ?_,?_,?_,?_,?_,?_⟩ <;> simp [arm,tail,head]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem attain (e : Arc) : |load witness e - x e| ≤ 67 := by
  rcases e with k|⟨i,k⟩
  all_goals simp [load,routingLoad,label_sum,demand,witness,DirectedPath.flow,arcListFlow,arm,tip]
  all_goals try cases i
  all_goals cases k
  all_goals simp [x,abs_le,first,second]
  all_goals norm_num

theorem exact_error :
    (∀ p : Routing tail head source (sink ∘ labels),
      ∃ e, 67 ≤ |routingLoad tail head (demand ∘ labels) p e - x e|) ∧
    (∃ p : Routing tail head source (sink ∘ labels),
      ∀ e, |routingLoad tail head (demand ∘ labels) p e - x e| ≤ 67) := by
  refine ⟨discrepancy,fun i => witness (labels i),fun e => ?_⟩
  have he : routingLoad tail head (demand ∘ labels) (terminal := sink ∘ labels)
      (fun i => witness (labels i)) e = load witness e :=
    Equiv.sum_comp labels (fun j => demand j * ((witness j).flow e : ℝ))
  rw [he]
  exact attain e

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 8 :=
  ⟨C1.bounds.1,(failure_iff_ge 8).mp eight⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 8 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (eight.mono hn)

end Msverify.Cascade
