/- Three-demand foundations without a supplied path decomposition.
   See CutsAndWindows.md. -/
import Msverify.Foundations
import Msverify.Foundations.K3Decomposition

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem k3_supply_by_membership (K : K3Instance tail head) (S : Finset V) :
    (∑ v ∈ S, lowerSupply tail head K v =
      (if K.source ∈ S then K.q + 1 else 0) -
      (if K.terminal 0 ∈ S then K.q else 0) -
      (if K.terminal 1 ∈ S then 1 else 0)) ∧
    (∑ v ∈ S, absorbedSupply tail head K v =
      (if K.source ∈ S then K.q + 2 else 0) -
      (if K.terminal 0 ∈ S then K.q else 0) -
      (if K.terminal 1 ∈ S then 1 else 0) -
      (if K.terminal 2 ∈ S then 1 else 0)) := by
  simp [lowerSupply,absorbedSupply,Finset.sum_sub_distrib,Finset.sum_ite_eq']

namespace K3FractionalFlow
variable (X : K3FractionalFlow tail head I)

omit [DecidableEq A] in
theorem commodity_crossing (i : Commodity3) (S : Finset V) :
    (∑ a ∈ outCut tail head S, X.commodity i a) - (∑ a ∈ inCut tail head S, X.commodity i a) =
      (if I.source ∈ S then I.demand i else 0) -
      (if I.terminal i ∈ S then I.demand i else 0) := by
  rw [← crossing_identity, ← sum_realEndpointBalance]
  exact Finset.sum_congr rfl fun v _ => X.divergence i v

theorem windows : K3WindowCertificate X :=
  k3_window_certificate X (X.pathDecomposition tail head)

theorem all_prefixes :
    ∃ position : A → ℕ, Function.Injective position ∧
      IsTopologicalArcPosition tail head position ∧
      ∀ i S τ, OrderedPrefixCrossingAt tail head I.source (I.demand i)
        (X.commodity i) position S τ :=
  X.prefix_crossing tail head (X.pathDecomposition tail head)

theorem closed_source (p : DirectedPath tail head I.source (I.terminal 2))
    (S : Finset V) (h : SuccessorClosed tail head S) (hs : I.source ∈ S) :
    K3SuccessorClosedCertificate X p S :=
  X.successor_closed_certificate (X.pathDecomposition tail head) p S h hs

theorem unreachable (i : Commodity3) (a : A)
    (ha : head a ∈ unreachableRegion tail head (I.terminal i)) :
    X.commodity i a = 0 :=
  flow_zero_of_head_unreachable tail head (X.pathDecomposition tail head i) ha

theorem lower_positive_iff (a : A) :
    0 < X.undiscountedLower a ↔ I.c < X.roundedAggregate a + X.lowerWindow a := by
  have hc : 0 < I.c := I.e2_pos
  rw [undiscountedLower, Int.lt_ceil, Int.cast_zero, lt_div_iff₀ hc, zero_mul,
    lt_max_iff, lt_self_iff_false, false_or, sub_pos]

theorem lower_zero_of_le (a : A) (ha : X.aggregate a ≤ I.c) :
    X.undiscountedLower a = 0 := by
  have hf := (X.windows.lower_absorption a).trans ha
  have h := not_lt.mpr hf
  rw [← X.lower_positive_iff] at h
  unfold undiscountedLower at *
  exact le_antisymm (not_lt.mp h) (Int.ceil_nonneg (div_nonneg (le_max_left _ _) I.e2_pos.le))

theorem discounted_zero_of_le
    (P : DirectedPath tail head I.source (I.terminal 2)) (a : A) (ha : X.aggregate a ≤ I.c) :
    X.discountedLower P a = 0 := by
  refine le_antisymm ((X.discountedLower_le_undiscountedLower P a).trans_eq
    (X.lower_zero_of_le a ha)) ?_
  exact Int.ceil_nonneg (div_nonneg (le_max_left _ _) I.e2_pos.le)

end K3FractionalFlow
end Msverify
