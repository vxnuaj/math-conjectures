/-
Second proof of graph Q1 using the complete words and their symbolic
certificates. At a finite PC1 cut missing the designated exit we
compare directly against S2X. No K37 cut theorem is used here.
-/
import Msverify.K3.Q1.CutWord

namespace Msverify.K3.Q1.Word

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)
variable (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)

include hm hq ho in
theorem s2x_cuts : ExtendedHoffmanCutCondition tail head X.undiscountedLower
    (s2xUpper X) (absorbedSupply tail head I) := by
  classical
  intro S
  by_cases h : ∃ a ∈ outCut tail head S, s2xUpper X a = none
  · exact .inl h
  push Not at h
  obtain ⟨d⟩ := cut_exists X hm hq ho (cap := none) (S := S) h (by simp)
  exact .inr (le_sub_iff_add_le.mpr d.bound)

include hq in
/-- The two profiles agree on a finite PC1 exit away from the
designation. The hypothesis of finiteness is essential here. -/
theorem away {a e : A} (hne : e ≠ a) (hf : pc1Upper X a e ≠ none) :
    s2xUpper X e = pc1Upper X a e := by
  classical
  by_cases ht : X.Thin e
  · simp [pc1Upper,hne,simultaneousCapUpper,s2xUpper,ht]
  have hmid : X.Mid e := by
    by_contra hn
    exact hf (by simp [pc1Upper,hne,simultaneousCapUpper,ht,hn])
  have hw : X.aggregate e < 2 * I.c + I.rho2 := by
    have h := hmid.2
    rw [I.d2_eq_c_add_rho2] at h
    linarith [show 0 < I.c from I.e2_pos]
  simp [pc1Upper,hne,simultaneousCapUpper,s2xUpper,ht,hmid,hq,hw]

include hm hq ho in
theorem pc1_cuts (a : A) (hmid : X.Mid a) (hz : X.commodity 2 a = 0) :
    ExtendedHoffmanCutCondition tail head X.undiscountedLower
      (pc1Upper X a) (absorbedSupply tail head I) := by
  classical
  intro S
  by_cases h : ∃ e ∈ outCut tail head S, pc1Upper X a e = none
  · exact .inl h
  push Not at h
  right
  by_cases ha : a ∈ outCut tail head S
  · by_contra hn
    let W : PC1CutWitness X a := ⟨S,h,ha,by omega⟩
    have hs : I.source ∉ S := W.source_not_mem X (X.pathDecomposition tail head) hm a hmid
    obtain ⟨d⟩ := cut_exists X hm hq ho (S := S) (cap := some a) h (by
      intro e he
      cases he
      exact ⟨hs,ha,hmid,hz⟩)
    exact hn (le_sub_iff_add_le.mpr d.bound)
  · have heq : ∀ e ∈ outCut tail head S, s2xUpper X e = pc1Upper X a e := by
      intro e he
      exact away X hq (by rintro rfl; exact ha he) (h e he)
    rcases s2x_cuts X hm hq ho S with ⟨e,he,hzero⟩ | hs
    · exact (h e he ((heq e he).symm.trans hzero)).elim
    · rw [le_sub_iff_add_le] at hs ⊢
      exact hs.trans_eq (Finset.sum_congr rfl fun e he => by rw [heq e he])

include hm hq ho in
/-- The complete symbolic route from real flows to both carriers.
It uses the same public predicates as Lemma OM. -/
theorem full_carriers :
    Nonempty (S2XCappedCarrier X) ∧
      ∀ a, X.Mid a → X.commodity 2 a = 0 → Nonempty (PC1CappedCarrier X a) := by
  have hdec := X.pathDecomposition tail head
  have hb := absorbedSupply_sum_zero (tail := tail) (head := head) (I := I)
  constructor
  · obtain ⟨n,hn⟩ := extendedBoundedTransshipment_of_cut tail head
      (s2xUpper_boundsValid X hdec) hb (s2x_cuts X hm hq ho)
    exact ⟨⟨n,hn.1,hn.2⟩⟩
  · intro a hmid hz
    obtain ⟨n,hn⟩ := extendedBoundedTransshipment_of_cut tail head
      (pc1Upper_boundsValid X hdec a hmid) hb (pc1_cuts X hm hq ho a hmid hz)
    exact ⟨⟨n,hn.1,hn.2⟩⟩

include hm hq ho in
theorem full_lemmaOM :
    Nonempty (S2XCappedCarrier X) ∧
      ∀ a, X.Mid a →
        head a ∈ unreachableRegion (tail := tail) (head := head) (I.terminal 2) →
        Nonempty (PC1CappedCarrier X a) := by
  obtain ⟨hs,hp⟩ := full_carriers X hm hq ho
  exact ⟨hs,fun a hmid hh => hp a hmid
    (pc1_capArc_third_zero X (X.pathDecomposition tail head) a hh)⟩

end Msverify.K3.Q1.Word
