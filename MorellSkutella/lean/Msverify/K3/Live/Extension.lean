/- Fixed-path versions of the archived lower systems and joint selection. -/
import Msverify.K3.Live.JointCarrier
import Msverify.K3.Historical.Pattern
import Msverify.K3.Core.SingleCap

namespace Msverify.K3.Extension
open Historical.Rules

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (Q : DirectedPath tail head I.source (I.terminal 0))
  (R : DirectedPath tail head I.source (I.terminal 1))
  (P : DirectedPath tail head I.source (I.terminal 2))

def Supports (n : A → ℤ) : Prop :=
  Carrier (I := I) n ∧ ∀ a, X.discountedLower P a ≤ n a

def Absorbs (N : A → ℤ) : Prop :=
  (∀ v, div tail head N v = absorbedSupply tail head I v) ∧
  ∀ a, P.flow a ≤ N a ∧ X.undiscountedLower a ≤ N a

theorem add_iff (hm : I.m = 1) (n : A → ℤ) :
    Supports X P n ↔ Absorbs X P (fun a => n a + P.flow a) := by
  have hd (v : V) := absorbedSupply_sub_third (I := I) v
  simp only [Supports,Carrier,Absorbs,div_pointwise_add,P.div_flow tail head]
  constructor
  · rintro ⟨⟨hn,hb⟩,hl⟩
    refine ⟨fun v => by rw [hb,← hd]; omega,fun a => ⟨by linarith [hn a],?_⟩⟩
    exact (Live.lower_count_iff X hm a _ _ (add_nonneg (hn a) (P.flow_nonneg a))).mpr
      ((lower_iff X n P a).mp (hl a)).2
  · rintro ⟨hb,hl⟩
    have hn (a) : 0 ≤ n a := by linarith [(hl a).1]
    refine ⟨⟨hn,fun v => by rw [← hd]; linarith [hb v]⟩,fun a => ?_⟩
    exact (lower_iff X n P a).mpr ⟨hn a,
      (Live.lower_count_iff X hm a _ _ (add_nonneg (hn a) (P.flow_nonneg a))).mp (hl a).2⟩

theorem subtract_iff (hm : I.m = 1) (N : A → ℤ) :
    Supports X P (subtractPath tail head N P) ↔ Absorbs X P N := by
  rw [add_iff X P hm]
  simp only [subtractPath,sub_add_cancel]

def EntryTest (L : A → ℤ) : Prop :=
  ∀ S : Finset V, SuccessorClosed tail head S →
    (∑ a ∈ inCut tail head S, L a) ≤
      (if I.terminal 0 ∈ S then I.q else 0) + (if I.terminal 1 ∈ S then 1 else 0)

include X P in
theorem test_iff (L : A → ℤ) (hn : ∀ a, 0 ≤ L a)
    (hz : ∀ S : Finset V, SuccessorClosed tail head S → I.source ∈ S →
      ∀ a ∈ inCut tail head S, L a = 0) :
    (∃ n, Carrier (I := I) n ∧ ∀ a, L a ≤ n a) ↔ EntryTest (I := I) L := by
  constructor
  · rintro ⟨n,h,hl⟩ S hc
    by_cases hs : I.source ∈ S
    · rw [Finset.sum_eq_zero (hz S hc hs)]
      split_ifs <;> linarith [I.one_le_q]
    · rw [← carrier_inCut_sum (I := I) n h.2 S hc hs]
      exact Finset.sum_le_sum fun a _ => hl a
  · intro ht
    let U : A → ExtendedUpper := fun _ => none
    have hv : ExtendedBoundsValid L U := fun a => ⟨hn a,by simp [U]⟩
    have hcut : ExtendedHoffmanCutCondition tail head L U (lowerSupply tail head I) := by
      intro S
      by_cases ho : (outCut tail head S).Nonempty
      · obtain ⟨a,ha⟩ := ho
        exact Or.inl ⟨a,ha,rfl⟩
      right
      have hc : outCut tail head S = ∅ := Finset.not_nonempty_iff_eq_empty.mp ho
      rw [hc,Finset.sum_empty,zero_sub]
      by_cases hs : I.source ∈ S
      · have h := X.successor_closed_certificate (X.pathDecomposition _ _) P S hc hs
        rw [h.lower_supply_sum_zero,Finset.sum_eq_zero (hz S hc hs),neg_zero]
      · rw [lowerSupply_sum_of_source_not_mem S hs,neg_le_neg_iff]
        exact ht S hc
    obtain ⟨n,h⟩ := extendedBoundedTransshipment_of_cut tail head hv
      (lowerSupply_sum_zero (I := I)) hcut
    exact ⟨n,⟨fun a => (hn a).trans (h.1 a).1,h.2⟩,fun a => (h.1 a).1⟩

def Thresholds : Prop := ∀ a,
  (X.aggregate a < I.d2 → Q.flow a + R.flow a ≤ 1) ∧
  (X.aggregate a < I.d3 → Q.flow a + P.flow a ≤ 1) ∧
  (X.aggregate a < I.d2 + I.d3 - I.d1 → R.flow a + P.flow a ≤ 1) ∧
  (X.aggregate a < I.d2 + I.d3 → Q.flow a + R.flow a + P.flow a ≤ 2)

def Extends : Prop := ∃ n, Carrier (I := I) n ∧ ∀ a, JS.Rows X n Q R P a

theorem fixed :
    Extends X Q R P ↔ Thresholds X Q R P ∧
      EntryTest (I := I) (fun a => max (X.discountedLower P a) (Q.flow a + R.flow a)) := by
  rw [← test_iff X P _ (fun a => le_max_of_le_left (X.discountedLower_nonneg P a)) (by
    intro S hc hs a ha
    have h := X.successor_closed_certificate (X.pathDecomposition _ _) P S hc hs
    rw [(h.in_cut_zero a ha).discounted_lower_zero,
      Q.flow_zero_on_inCut_of_successorClosed hc hs ha,R.flow_zero_on_inCut_of_successorClosed hc hs ha]
    norm_num)]
  constructor
  · rintro ⟨n,h,hr⟩
    exact ⟨fun a => (hr a).2.2,n,h,fun a =>
      max_le ((lower_iff X n P a).mpr ⟨h.1 a,(hr a).1⟩) (hr a).2.1⟩
  · rintro ⟨ht,n,h,hl⟩
    exact ⟨n,h,fun a => ⟨((lower_iff X n P a).mp (max_le_iff.mp (hl a)).1).2,
      (max_le_iff.mp (hl a)).2,ht a⟩⟩

omit [Fintype V] in
theorem joint_iff : JS.At X ↔ ∃ Q R P, Extends X Q R P :=
  ⟨fun ⟨n,h,b,Q,R,P,r⟩ => ⟨Q,R,P,n,⟨h,b⟩,r⟩,
    fun ⟨Q,R,P,n,h,r⟩ => ⟨n,h.1,h.2,Q,R,P,r⟩⟩

end Msverify.K3.Extension

namespace Msverify.K3.Extension
open Historical.Rules Historical.Parallel.Greedy
theorem good_does_not_extend :
    Safe X (Q 0) R P ∧ ¬Extends X (Q 0) R P ∧ Extends X (Q 1) R P := by
  refine ⟨preference.2.2.2,?_,?_⟩
  · rintro ⟨n,h,r⟩
    exact no_completion ⟨n,h,fun a => (r a).2.1,
      fun a => (lower_iff _ _ _ a).mpr ⟨h.1 a,(r a).1⟩⟩
  · obtain ⟨h,r,_⟩ := (plain_iff _ _ _ _ _).mp alternative
    exact ⟨carrier,h,r⟩

end Msverify.K3.Extension
