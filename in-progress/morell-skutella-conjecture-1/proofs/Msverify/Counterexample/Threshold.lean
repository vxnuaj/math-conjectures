/- The least number of destinations admitting failure. -/
import Msverify.Counterexample.Complement
import Msverify.Counterexample.Padding
import Msverify.EstablishedBounds.Aggregate

namespace Msverify.C1
open scoped Classical

theorem counterexampleAt_of_fifteen_le {n : ℕ} [NeZero n] (hn : 15 ≤ n) :
    CounterexampleAt n := Complement.fifteen.mono hn

theorem exists_bad_index : ∃ i : ℕ, CounterexampleAt (i+1) :=
  ⟨14,Complement.fifteen⟩

noncomputable def firstFailure := Nat.find exists_bad_index + 1

theorem failure_iff_ge (n : ℕ) [NeZero n] : CounterexampleAt n ↔ firstFailure ≤ n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    constructor
    · exact fun h => Nat.succ_le_succ (Nat.find_min' exists_bad_index h)
    · exact fun h => (Nat.find_spec exists_bad_index).mono h

theorem valid_iff_lt (n : ℕ) [NeZero n] : At n ↔ n < firstFailure := by
  rw [← not_le, ← failure_iff_ge, counterexampleAt_iff, not_not]

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 15 :=
  ⟨(valid_iff_lt 2).mp two, (failure_iff_ge 15).mp Complement.fifteen⟩

theorem three_iff : ThreeDemands ↔ 4 ≤ firstFailure := valid_iff_lt 3

end Msverify.C1
