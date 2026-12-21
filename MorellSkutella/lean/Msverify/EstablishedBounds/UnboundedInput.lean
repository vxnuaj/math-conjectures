/- Reference feasibility and price normalization. -/
import Msverify.EstablishedBounds.UnboundedRows

namespace Msverify.Unbounded
open EstablishedBounds
variable {n : ℕ}

theorem minD (n : ℕ) : 21 ≤ D n := by unfold D; omega

theorem range_gap (i : Fin n) : 3 ≤ gap i.castSucc ∧ gap i.castSucc ≤ D n - 19 := by
  simp only [gap,Fin.val_castSucc,D]
  omega

theorem distinct : Function.Injective (sink (n:=n)) := by
  intro i j h
  simpa [sink,pn] using h

theorem off (i : Fin 4) : sink (n:=n) i ≠ none := by simp [sink,pn]

theorem demand_pos (i : Fin 4) : 0 < demand n i := by
  apply Int.cast_pos.mpr
  have := minD n
  fin_cases i <;> simp [qty] <;> omega

theorem largest (n : ℕ) : C1.largest (demand n) = (D n : ℝ) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    apply Int.cast_le.mpr
    fin_cases i <;> simp [qty]
  exact Finset.le_sup' (demand n) (Finset.mem_univ (0 : Fin 4))

theorem positive (a : Arc n) : 0 < x n a := by
  apply Int.cast_pos.mpr
  have := minD n
  rcases a with a|⟨i,a⟩|a
  · change 0 < px (D n) a
    fin_cases a <;> simp [px] <;> omega
  · have := range_gap i
    change 0 < mx (D n) (gap i.castSucc) a
    fin_cases a <;> simp [mx] <;> omega
  · change 0 < tx (D n) a
    fin_cases a <;> simp [tx] <;> omega

theorem reference_prev (j : Fin (n+1)) :
    prev (ref n) j = ![gap j,D n - 1,D n - 1,D n - 1] := by
  induction j using Fin.cases with
  | zero =>
    rw [prev_zero,edgeP]
    funext b
    fin_cases b <;> simp [P,ref,pack,px,gap,D]
    omega
  | succ i =>
    rw [prev_succ,edgeM]
    funext b
    fin_cases b <;> simp [M,ref,pack,mx,gap]
    omega

theorem reference_int (n : ℕ) (w : Node n) :
    div (tail n) (head n) (ref n) w = intMultiflowBalance none sink (qty (D n)) w := by
  apply (balance _ _).mp _ w
  refine ⟨?_, fun i => ?_, ?_⟩
  · change RP (px (D n)) _
    constructor <;> simp [px,qty] <;> omega
  · rw [reference_prev]
    change RM (mx (D n) (gap i.castSucc)) _
    constructor <;> simp [mx] <;> omega
  · rw [reference_prev, show gap (Fin.last n) = 2 by simp [gap]]
    change RT (tx (D n)) _
    constructor <;> simp [tx] <;> omega

theorem cast_balance (n : ℕ) (w : Node n) :
    (intMultiflowBalance none sink (qty (D n)) w : ℝ) =
      multiflowBalance none sink (demand n) w := by
  simp [intMultiflowBalance,multiflowBalance,endpointBalance,realEndpointBalance,demand]

theorem input (n : ℕ) : C1.EquationOne (tail n) (head n) none sink (demand n) (x n) := by
  rw [C1.equationOne_iff distinct off]
  refine ⟨fun a => (positive a).le,fun w => ?_⟩
  unfold x
  rw [div_intCast,reference_int,cast_balance]

theorem paid (y : Arc n → ℝ) : cost price y = y (.inl 22) := by
  simp [price,cost]

theorem reference_cost (n : ℕ) : cost price (x n) = 18 := by
  rw [paid]
  change ((18 : ℤ) : ℝ) = 18
  norm_num

theorem price_nonneg (a : Arc n) : 0 ≤ price a := by
  unfold price
  split <;> norm_num

end Msverify.Unbounded
