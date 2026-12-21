/-
# UnitsOfN.lean — Layer 5: the units-of-n tight-set equality (UN(1))

K13, part (1). See UnitsOfNFull.lean for the full statement with
parts (2) and (3), including decomposition with a designated pair.
Units.md gives the proof and references.

Encoding of UN(1): `S` is successor-closed (`outCut = ∅`); the carrier `n`
has divergence `b`; "tight" is the hypothesis that the entering lower
bounds sum to `−b(S)` (which for `s ∉ S` equals the manuscript's `R(S)`);
the conclusion is arcwise equality `n = lo` on `δ⁻(S)`.

All hypotheses are explicit; integrality is over ℤ (the manuscript's flows
are integral here).
-/
import Msverify.Shared.Basic
import Msverify.Shared.DirectedCuts
import Msverify.Shared.FiniteSumEquality

namespace Msverify

variable {V A : Type*} [Fintype A] [DecidableEq V]

/-- **Theorem UN(1) (tight-set arcwise equality).** -/
theorem units_of_n_tight (tail head : A → V) (n lo : A → ℤ) (b : V → ℤ)
    (S : Finset V)
    (hdiv : ∀ v, div tail head n v = b v)
    (hsc : outCut tail head S = ∅)
    (hle : ∀ a, lo a ≤ n a)
    (htight : ∑ a ∈ inCut tail head S, lo a = - ∑ v ∈ S, b v) :
    ∀ a ∈ inCut tail head S, n a = lo a := by
  have hcross : ∑ a ∈ inCut tail head S, n a = - ∑ v ∈ S, b v := by
    have h := inCut_sum_of_successor_closed tail head n S hsc
    rw [h]
    congr 1
    exact Finset.sum_congr rfl (fun v _ => hdiv v)
  apply eq_of_pointwise_le_of_sum_le (fun a _ => hle a)
  rw [hcross, htight]

end Msverify
