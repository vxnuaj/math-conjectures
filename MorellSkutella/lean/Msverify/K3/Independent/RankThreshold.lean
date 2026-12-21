/- Destination classification and the effect of lowering the third input. -/
import Msverify.K3.Independent.RankThree
import Msverify.Counterexample.Four
import Msverify.K3.Independent.LightPrice

namespace Msverify.K3.LastEvent

theorem minimum : C1.firstFailure = 4 := Four.exact_question.mp three

theorem classification (n : ℕ) [NeZero n] : C1.At n ↔ n ≤ 3 := by
  rw [C1.valid_iff_lt, minimum]
  omega

theorem failure (n : ℕ) [NeZero n] : C1.CounterexampleAt n ↔ 4 ≤ n := by
  rw [C1.failure_iff_ge, minimum]

theorem reduce_light {D b c : ℝ} (hc : 0 < c) (hle : c ≤ b) (hd : b ≤ D) :
    Amplify.Claim false true D b c :=
  Amplify.downward ((hc.trans_le hle).trans_le hd) hc hle
    (LightPrice.supported three (hc.trans_le hle) hd)

theorem free_direct {D b : ℝ} (hb : 0 < b) (hd : b ≤ D) : LightPrice.Estimate D b 0 :=
  LightPrice.zero_price three hb hd

end Msverify.K3.LastEvent
