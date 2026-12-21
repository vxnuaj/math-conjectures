/- The reverse sweep applies to the obstruction to direct count rounding. -/
import Msverify.K3.Independent.Sweep
import Msverify.K3.Live.DirectFailure

namespace Msverify.K3.Independent.Control

open Direct.Failure

def order : List A := [3,6,7,4,5,1,2,0]

theorem sweep : Sweep tail head X.aggregate K.source order (mass K.demand K.terminal) ∅ := by
  have hh : X.aggregate = fun a => (x a : ℝ) := funext data
  rw [hh]
  have tail0 : tail 0 = 0 := rfl
  have tail1 : tail 1 = 0 := rfl
  have tail2 : tail 2 = 1 := rfl
  have tail3 : tail 3 = 1 := rfl
  have tail4 : tail 4 = 2 := rfl
  have tail5 : tail 5 = 2 := rfl
  have tail6 : tail 6 = 3 := rfl
  have tail7 : tail 7 = 3 := rfl
  have head0 : head 0 = 1 := rfl
  have head1 : head 1 = 5 := rfl
  have head2 : head 2 = 2 := rfl
  have head3 : head 3 = 4 := rfl
  have head4 : head 4 = 3 := rfl
  have head5 : head 5 = 5 := rfl
  have head6 : head 6 = 4 := rfl
  have head7 : head 7 = 6 := rfl
  have x0 : x 0 = 10 := rfl
  have x1 : x 1 = 2 := rfl
  have x2 : x 2 = 8 := rfl
  have x3 : x 3 = 2 := rfl
  have x4 : x 4 = 5 := rfl
  have x5 : x 5 = 3 := rfl
  have x6 : x 6 = 3 := rfl
  have x7 : x 7 = 2 := rfl
  unfold order
  refine Sweep.next ?_ ?_ ?_ (Sweep.next ?_ ?_ ?_ (Sweep.next ?_ ?_ ?_
    (Sweep.next ?_ ?_ ?_ (Sweep.next ?_ ?_ ?_ (Sweep.next ?_ ?_ ?_
    (Sweep.next ?_ ?_ ?_ (Sweep.next ?_ ?_ ?_ (Sweep.done _ _ ?_))))))))
  all_goals norm_num [Safe,move,mass,Fin.sum_univ_three,K,d,t,Matrix.cons_val_two, *]
  all_goals try simp +decide
  all_goals try norm_num
  intro v
  fin_cases v <;> simp +decide <;> norm_num

theorem applies : ∃ r : Routing tail head K.source K.terminal,
    ∀ a, |routingLoad tail head K.demand r a - X.aggregate a| ≤ 5 := by
  refine routing_of_sweep K.dag K.terminal_ne_source (by norm_num) ?_ sweep
    (by decide) (fun a ha => False.elim (ha ?_))
  · intro i
    fin_cases i <;> norm_num [K,d,Matrix.cons_val_two]
  · exact (show ∀ a : A, a ∈ order by decide) a

end Msverify.K3.Independent.Control
