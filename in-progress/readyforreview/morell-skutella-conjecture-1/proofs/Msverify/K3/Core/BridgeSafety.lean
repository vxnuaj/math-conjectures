/-
# BridgeSafety.lean — Stage 3 / K07--K07a

The unique-exit mass identity and its conditional routing consequence are
formalized separately.  The second theorem retains the indispensable
no-excursion hypothesis.
-/
import Msverify.K3.Core.DamageAndLowerSide

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Total demand of terminals outside a vertex set. -/
def outsideDemand (I : K3Instance tail head) (S : Finset V) : ℝ :=
  ∑ i, if I.terminal i ∉ S then I.demand i else 0

omit [Fintype A] in
theorem sum_multiflowBalance_of_source_mem
    (S : Finset V) (hs : I.source ∈ S) :
    (∑ v ∈ S,
      multiflowBalance I.source I.terminal I.demand v) =
      outsideDemand I S := by
  classical
  unfold multiflowBalance outsideDemand
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_realEndpointBalance]
  by_cases ht : I.terminal i ∈ S <;> simp [hs, ht]

/-- **K07 / B, exact identity.**  A unique exit carries the outside demand
plus all entering fractional mass. -/
theorem uniqueExit_aggregate_eq
    (X : K3FractionalFlow tail head I)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S) :
    X.aggregate exit =
      outsideDemand I S +
        ∑ a ∈ inCut tail head S, X.aggregate a := by
  have hcross := crossing_identity tail head X.aggregate S
  have hdivsum :
      (∑ v ∈ S, div tail head X.aggregate v) =
        outsideDemand I S := by
    calc
      (∑ v ∈ S, div tail head X.aggregate v) =
          ∑ v ∈ S,
            multiflowBalance I.source I.terminal I.demand v := by
        apply Finset.sum_congr rfl
        intro v _
        exact (X.isFractional tail head).2 v
      _ = outsideDemand I S :=
        sum_multiflowBalance_of_source_mem S hs
  rw [hout] at hcross
  simp only [Finset.sum_singleton] at hcross
  rw [hdivsum] at hcross
  linarith

/-- K07's mass inequality. -/
theorem outsideDemand_le_uniqueExit
    (X : K3FractionalFlow tail head I)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S) :
    outsideDemand I S ≤ X.aggregate exit := by
  rw [uniqueExit_aggregate_eq X S exit hout hs]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun i _ => X.nonneg i a)

/-- Every path to an outside terminal uses the unique exit. -/
theorem outsideTerminalPath_uses_uniqueExit
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (i : Commodity3) (ht : I.terminal i ∉ S)
    (P : DirectedPath tail head I.source (I.terminal i)) :
    P.flow exit = 1 := by
  have hcross := P.crossing_count S
  have hinNonneg :
      0 ≤ ∑ a ∈ inCut tail head S, P.flow a := by
    simpa [DirectedPath.arcCount] using
      P.arcCount_nonneg (inCut tail head S)
  have hle := P.flow_le_one exit
  rw [hout] at hcross
  simp [DirectedPath.arcCount, hs, ht] at hcross
  omega

/-- A selected routing has no excursion through the unique exit when every
commodity using it has its terminal outside. -/
def NoExitExcursion
    (route : Routing tail head I.source I.terminal)
    (S : Finset V) (exit : A) : Prop :=
  ∀ i, (route i).flow exit = 1 → I.terminal i ∉ S

/-- **K07a, conditional safety.**  The no-excursion premise is explicit:
under it, selected load on a unique exit cannot exceed fractional load. -/
theorem uniqueExit_upperSafe_of_noExcursion
    (X : K3FractionalFlow tail head I)
    (route : Routing tail head I.source I.terminal)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (hno : NoExitExcursion route S exit) :
    routingLoad tail head I.demand route exit ≤ X.aggregate exit := by
  have hrouteOutside :
      routingLoad tail head I.demand route exit ≤ outsideDemand I S := by
    unfold routingLoad outsideDemand
    apply Finset.sum_le_sum
    intro i _
    rcases (route i).flow_eq_zero_or_one exit with hzero | hone
    · by_cases ht : I.terminal i ∈ S <;>
        simp [hzero, ht, (I.demand_pos i).le]
    · have ht := hno i hone
      simp [hone, ht, (I.demand_pos i).le]
  exact hrouteOutside.trans
    (outsideDemand_le_uniqueExit X S exit hout hs)

end Msverify
