/-
# UnblockabilityMass.lean — Stage 3 / K29

Only the narrow mass statement is formalized: an `s`-inside,
`t₃`-outside cut whose exits are all thin has at least two exits carrying
positive third-commodity flow.  No claim about occupied or usable path
slots is made.
-/
import Msverify.K3.Core.BridgeSafety

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- Exit arcs carrying positive third-commodity mass. -/
noncomputable def positiveThirdExits
    (X : K3FractionalFlow tail head I) (S : Finset V) : Finset A :=
  (outCut tail head S).filter fun a => 0 < X.commodity 2 a

/-- One commodity is bounded above by the aggregate load. -/
theorem K3FractionalFlow.commodity_le_aggregate
    (X : K3FractionalFlow tail head I)
    (i : Commodity3) (a : A) :
    X.commodity i a ≤ X.aggregate a := by
  unfold K3FractionalFlow.aggregate
  exact Finset.single_le_sum
    (fun j _ => X.nonneg j a) (Finset.mem_univ i)

/-- Removing zero third-commodity exits does not change their total mass. -/
theorem K3FractionalFlow.sum_positiveThirdExits_eq_outCut
    (X : K3FractionalFlow tail head I) (S : Finset V) :
    (∑ a ∈ positiveThirdExits X S, X.commodity 2 a) =
      ∑ a ∈ outCut tail head S, X.commodity 2 a := by
  classical
  unfold positiveThirdExits
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hpos : 0 < X.commodity 2 a
  · simp [hpos]
  · have hzero : X.commodity 2 a = 0 :=
      le_antisymm (le_of_not_gt hpos) (X.nonneg 2 a)
    simp [hpos, hzero]

/-- A source-inside, terminal-three-outside cut carries at least `d₃` of
third-commodity mass on its exits. -/
theorem K3FractionalFlow.d3_le_third_outCut_sum
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (ht3 : I.terminal 2 ∉ S) :
    I.d3 ≤ ∑ a ∈ outCut tail head S, X.commodity 2 a := by
  have hcross :=
    crossing_identity tail head (X.commodity 2) S
  have hdiv :
      (∑ v ∈ S, div tail head (X.commodity 2) v) = I.d3 := by
    calc
      (∑ v ∈ S, div tail head (X.commodity 2) v) =
          ∑ v ∈ S,
            realEndpointBalance I.source (I.terminal 2) I.d3 v := by
        apply Finset.sum_congr rfl
        intro v _
        simpa [K3Instance.d3] using X.divergence 2 v
      _ = I.d3 := by
        rw [sum_realEndpointBalance]
        simp [hs, ht3]
  have hinNonneg :
      0 ≤ ∑ a ∈ inCut tail head S, X.commodity 2 a :=
    Finset.sum_nonneg fun a _ => X.nonneg 2 a
  rw [hdiv] at hcross
  linarith

/-- **K29, narrow unblockability mass lemma.**  At least two distinct
thin exits carry positive `x³` mass. -/
theorem unblockabilityMass_two_positiveThirdExits
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hs : I.source ∈ S)
    (ht3 : I.terminal 2 ∉ S)
    (hthin : ∀ a ∈ outCut tail head S, X.Thin a) :
    2 ≤ (positiveThirdExits X S).card := by
  have hmass :
      I.d3 ≤ ∑ a ∈ positiveThirdExits X S, X.commodity 2 a := by
    rw [X.sum_positiveThirdExits_eq_outCut S]
    exact X.d3_le_third_outCut_sum S hs ht3
  by_contra hnot
  have hcard : (positiveThirdExits X S).card ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (positiveThirdExits X S).card with
      hzero | hpos
  · have hempty : positiveThirdExits X S = ∅ :=
      Finset.card_eq_zero.mp hzero
    rw [hempty] at hmass
    simp at hmass
    exact (not_le_of_gt I.d3_pos) hmass
  · have hone : (positiveThirdExits X S).card = 1 := by omega
    obtain ⟨exit, hexits⟩ := Finset.card_eq_one.mp hone
    have hexitPositive : exit ∈ positiveThirdExits X S := by
      rw [hexits]
      simp
    have hexitOut : exit ∈ outCut tail head S :=
      (Finset.mem_filter.mp hexitPositive).1
    have hx3_lt :
        X.commodity 2 exit < I.d3 :=
      (X.commodity_le_aggregate 2 exit).trans_lt
        (hthin exit hexitOut)
    rw [hexits] at hmass
    simp at hmass
    exact (not_le_of_gt hx3_lt) hmass

end Msverify
