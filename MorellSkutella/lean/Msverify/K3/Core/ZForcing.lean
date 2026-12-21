/-
# ZForcing.lean — Stage 3 / K27

This file formalizes exactly the canonical source-inside, single-crossing
Z-forcing lemma.  See Outside.lean for the scope and refutation of K28.
-/
import Msverify.K3.Core.BridgeSafety
import Msverify.K3.Core.FinalCap

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Every commodity demand is at least the smallest demand `d₃`. -/
theorem K3Instance.d3_le_demand
    (I : K3Instance tail head) (i : Commodity3) :
    I.d3 ≤ I.demand i := by
  fin_cases i
  · exact I.d3_le_d2.trans I.d2_le_d1
  · exact I.d3_le_d2
  · exact le_rfl

/-- If terminal `i` is outside `S`, its demand is one of the nonnegative
summands in `outsideDemand I S`. -/
theorem demand_le_outsideDemand_of_terminal_not_mem
    (I : K3Instance tail head)
    (S : Finset V) (i : Commodity3)
    (ht : I.terminal i ∉ S) :
    I.demand i ≤ outsideDemand I S := by
  unfold outsideDemand
  have hnonneg :
      ∀ j : Commodity3,
        0 ≤ if I.terminal j ∉ S then I.demand j else 0 := by
    intro j
    by_cases hj : I.terminal j ∉ S
    · simp [hj, (I.demand_pos j).le]
    · simp [hj]
  calc
    I.demand i =
        (if I.terminal i ∉ S then I.demand i else 0) := by
          simp [ht]
    _ ≤ ∑ j, if I.terminal j ∉ S then I.demand j else 0 := by
      exact Finset.single_le_sum
        (fun j _ => hnonneg j) (Finset.mem_univ i)

/-- In the source-inside single-thin-exit configuration, every terminal
must lie inside the cut.  This is the placement step that cannot be omitted
from the Z-forcing proof. -/
theorem K3FractionalFlow.singleThinExit_all_terminals_inside
    (X : K3FractionalFlow tail head I)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (hthin : X.Thin exit) :
    ∀ i, I.terminal i ∈ S := by
  intro i
  by_contra ht
  have hdemand :
      I.demand i ≤ outsideDemand I S :=
    demand_le_outsideDemand_of_terminal_not_mem I S i ht
  have houtside :
      outsideDemand I S ≤ X.aggregate exit :=
    outsideDemand_le_uniqueExit X S exit hout hs
  have hd3 :
      I.d3 ≤ X.aggregate exit :=
    (I.d3_le_demand i).trans (hdemand.trans houtside)
  exact (not_lt_of_ge hd3) hthin

/-- With all endpoints inside a unique-exit cut, the entering aggregate
mass equals the exit load. -/
theorem K3FractionalFlow.inCut_sum_eq_uniqueExit_of_all_inside
    (X : K3FractionalFlow tail head I)
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (hall : ∀ i, I.terminal i ∈ S) :
    (∑ a ∈ inCut tail head S, X.aggregate a) =
      X.aggregate exit := by
  have hidentity := uniqueExit_aggregate_eq X S exit hout hs
  have houtside : outsideDemand I S = 0 := by
    unfold outsideDemand
    apply Finset.sum_eq_zero
    intro i _
    simp [hall i]
  rw [houtside] at hidentity
  linarith

/-- Every entering hard lower count vanishes in the source-inside
single-thin-exit configuration. -/
theorem K3FractionalFlow.singleThinExit_inLower_eq_zero
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit})
    (hs : I.source ∈ S)
    (hthin : X.Thin exit) :
    ∀ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
  have hall :=
    X.singleThinExit_all_terminals_inside S exit hout hs hthin
  have hinSum :
      (∑ a ∈ inCut tail head S, X.aggregate a) =
        X.aggregate exit :=
    X.inCut_sum_eq_uniqueExit_of_all_inside S exit hout hs hall
  intro a ha
  by_contra hlower
  have hcert := k3_window_certificate X hdec
  have hlowerPos :
      (1 : ℤ) ≤ X.undiscountedLower a := by
    have := X.undiscountedLower_nonneg a
    omega
  have hcLower :
      I.c * (X.undiscountedLower a : ℝ) <
        X.aggregate a := by
    have := (lt_div_iff₀ I.e2_pos).mp
      ((hcert.lower_support a hlower).2.2.1)
    simpa [K3Instance.c, mul_comm] using this
  have hc_lt_arc : I.c < X.aggregate a := by
    have hlowerCast :
        (1 : ℝ) ≤ (X.undiscountedLower a : ℝ) := by
      exact_mod_cast hlowerPos
    have hcLe :
        I.c ≤ I.c * (X.undiscountedLower a : ℝ) :=
      by
        simpa [K3Instance.c] using
          mul_le_mul_of_nonneg_left hlowerCast I.e2_pos.le
    exact hcLe.trans_lt hcLower
  have harc_le_sum :
      X.aggregate a ≤
        ∑ b ∈ inCut tail head S, X.aggregate b := by
    exact Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg fun i _ => X.nonneg i b) ha
  have hexit_le_c : X.aggregate exit ≤ I.c := by
    exact hthin.le.trans
      (by simpa [K3Instance.c, K3Instance.e3] using I.e3_le_e2)
  linarith

/-- **K27 / ZS.**  Let `Z⁰` contain only thin arcs.  If the source lies in
`S`, every exit of `S` lies in `Z⁰`, and there is exactly one exit, then
the lower-system Hoffman left side is exactly zero (and hence is `< 1`).

The equality is stronger than the paper's stated `≤ 0 < 1`. -/
theorem zForcing_singleCrossing_sourceInside
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (Z0 : Finset A)
    (hZthin : ∀ a ∈ Z0, X.Thin a)
    (S : Finset V)
    (houtZ : outCut tail head S ⊆ Z0)
    (hcard : (outCut tail head S).card = 1)
    (hs : I.source ∈ S) :
    (∑ v ∈ S, lowerSupply tail head I v) +
        ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
  obtain ⟨exit, hout⟩ := Finset.card_eq_one.mp hcard
  have hexitMem : exit ∈ outCut tail head S := by
    rw [hout]
    simp
  have hthin : X.Thin exit :=
    hZthin exit (houtZ hexitMem)
  have hall :=
    X.singleThinExit_all_terminals_inside S exit hout hs hthin
  have hinLower :
      ∑ a ∈ inCut tail head S, X.undiscountedLower a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact X.singleThinExit_inLower_eq_zero
      hdec S exit hout hs hthin a ha
  have hsupply :
      ∑ v ∈ S, lowerSupply tail head I v = 0 := by
    rw [lowerSupply_sum]
    have ht0 := hall 0
    have ht1 := hall 1
    simp [hs, ht0, ht1]
  rw [hsupply, hinLower]
  norm_num

/-- The exact integer non-violation form used by Hoffman arguments. -/
theorem zForcing_singleCrossing_sourceInside_lt_one
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (Z0 : Finset A)
    (hZthin : ∀ a ∈ Z0, X.Thin a)
    (S : Finset V)
    (houtZ : outCut tail head S ⊆ Z0)
    (hcard : (outCut tail head S).card = 1)
    (hs : I.source ∈ S) :
    (∑ v ∈ S, lowerSupply tail head I v) +
        ∑ a ∈ inCut tail head S, X.undiscountedLower a < 1 := by
  rw [zForcing_singleCrossing_sourceInside
    X hdec Z0 hZthin S houtZ hcard hs]
  norm_num

end Msverify
