/- A strict placement bound for all designated-mid witnesses. -/
import Msverify.K3.Core.Counterexamples
import Msverify.K3.Core.NearSupply
import Msverify.K3.Q1.PC1Correspondence

namespace Msverify.K3.Corner
open Caps Q1
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (a : A)

theorem ordinary_exit (W : PC1CutWitness X a) (e : A)
    (he : e ∈ outCut tail head W.set) (hne : e ≠ a) :
    z X e ≤ ((pc1Upper X a e).getD 0 : ℤ) := by
  have hf := W.finite e he
  rw [pc1Upper,if_neg hne,simultaneousCapUpper] at hf ⊢
  split_ifs at * with ht hm
  · exact (Int.le_ceil _).trans (by exact_mod_cast (rows X e).2.2.1 ht)
  · refine (Int.le_ceil _).trans ?_
    exact_mod_cast ((rows X e).2.2.2.1 hm).trans (show (2 : ℤ) ≤ I.q + 1 by linarith [I.one_le_q])
  · exact (hf rfl).elim

theorem placement (hm : I.m = 1) (ha : X.Mid a) (W : PC1CutWitness X a) :
    I.source ∉ W.set ∧ I.terminal 1 ∈ W.set ∧
    2 * I.c - I.rho2 ≤ X.aggregate a - I.rho1 * X.normalized 0 a ∧
    I.c < 2 * I.rho2 - I.rho1 * X.normalized 0 a ∧ I.c/2 < I.rho2 := by
  have hc : 0 < I.c := I.e2_pos
  have hu := PC1CutWitness.source_not_mem X (X.pathDecomposition _ _) hm a ha W
  have h := cut_eq X W.set
  rw [crossing_identity,sub_mul,X.aggregate_cut_eq_absorbed_residuals hm,if_neg hu] at h
  have hi : (∑ e ∈ inCut tail head W.set, (X.undiscountedLower e : ℝ)) ≤
      ∑ e ∈ inCut tail head W.set, z X e :=
    Finset.sum_le_sum fun e _ => Int.le_floor.mp (rows X e).2.1
  have hv : (∑ e ∈ outCut tail head W.set, (((pc1Upper X a e).getD 0 : ℤ) : ℝ)) + 1 ≤
      (∑ v ∈ W.set, (absorbedSupply tail head I v : ℝ)) +
        ∑ e ∈ inCut tail head W.set, (X.undiscountedLower e : ℝ) := by
    exact_mod_cast W.violation
  have he := W.designated_exit
  have ho : (∑ e ∈ outCut tail head W.set, z X e) + 1 ≤
      (∑ e ∈ outCut tail head W.set, (((pc1Upper X a e).getD 0 : ℤ) : ℝ)) + z X a := by
    rw [← Finset.add_sum_erase _ _ he,← Finset.add_sum_erase _ (fun e =>
      (((pc1Upper X a e).getD 0 : ℤ) : ℝ)) he]
    have hh := Finset.sum_le_sum (s := (outCut tail head W.set).erase a)
      fun e h' => ordinary_exit X a W e (Finset.mem_erase.mp h').2 (Finset.mem_erase.mp h').1
    have h1 : (pc1Upper X a a).getD 0 = 1 := by simp [pc1Upper]
    rw [h1,Int.cast_one]
    linarith
  push_cast at h
  have hz : z X a * I.c = X.aggregate a - I.rho1 * X.normalized 0 a := div_mul_cancel₀ _ hc.ne'
  have key : 2 * I.c ≤ X.aggregate a - I.rho1 * X.normalized 0 a +
      I.rho2 * (if I.terminal 1 ∈ W.set then 1 else 0) := by
    linarith [mul_le_mul_of_nonneg_right hi hc.le,mul_le_mul_of_nonneg_right hv hc.le,
      mul_le_mul_of_nonneg_right ho hc.le]
  have hm' : X.aggregate a < I.c + I.rho2 := by
    unfold K3Instance.rho2 K3Instance.c
    linarith [ha.2]
  have hp := mul_nonneg I.rho1_nonneg (X.normalized_nonneg 0 a)
  have h2 : I.terminal 1 ∈ W.set := by
    by_contra ht
    rw [if_neg ht] at key
    linarith [(show I.rho2 < I.c from I.rho2_lt_e3.trans_le I.e3_le_e2)]
  rw [if_pos h2] at key
  exact ⟨hu,h2,by linarith,by linarith,by linarith⟩

def Feasible : Prop := ∃ N, ExtendedBoundedTransshipment tail head X.undiscountedLower
  (pc1Upper X a) (absorbedSupply tail head I) N

theorem witness (hm : I.m = 1) (ha : X.Mid a) (h : ¬Feasible X a) :
    Nonempty (PC1CutWitness X a) := by
  classical
  have hd := X.pathDecomposition tail head
  unfold Feasible at h
  rw [extendedBoundedTransshipment_iff_cut tail head (pc1Upper_boundsValid X hd a ha)
    (absorbedSupply_sum_zero (I := I))] at h
  unfold ExtendedHoffmanCutCondition at h
  push Not at h
  obtain ⟨S,hf,hv⟩ := h
  have he : a ∈ outCut tail head S := by
    by_contra hne
    have hh (e) (hmem : e ∈ outCut tail head S) :
        pc1Upper X a e = simultaneousCapUpper X 1 (I.q+1) e :=
      if_neg (show e ≠ a from fun heq => hne (heq ▸ hmem))
    rcases capM1_cut X hd hm S with ⟨e,he,h0⟩|hc
    · exact hf e he ((hh e he).trans h0)
    · have hsum := Finset.sum_congr (s₁ := outCut tail head S) rfl
        (fun e he => congrArg (fun u : ExtendedUpper => u.getD 0) (hh e he))
      change (∑ e ∈ outCut tail head S, (pc1Upper X a e).getD 0) =
        ∑ e ∈ outCut tail head S, (simultaneousCapUpper X 1 (I.q+1) e).getD 0 at hsum
      rw [hsum] at hv
      exact (not_lt.mpr hc) hv
  exact ⟨⟨S,hf,he,by omega⟩⟩

theorem cap (hm : I.m = 1) (ha : X.Mid a)
    (h : I.rho2 ≤ I.c/2 ∨ X.aggregate a - I.rho1 * X.normalized 0 a < 2*I.c - I.rho2 ∨
      2 * I.rho2 - I.rho1 * X.normalized 0 a ≤ I.c) : Feasible X a := by
  by_contra hf
  obtain ⟨W⟩ := witness X a hm ha hf
  obtain ⟨_,_,he,hs,hr⟩ := placement X a hm ha W
  rcases h with h|h|h <;> linarith

theorem lone (hm : I.m = 1) (ha : X.Mid a)
    (h : ¬∃ n, (∀ e, X.undiscountedLower e ≤ n e) ∧ n a ≤ 1 ∧
        ∀ v, div tail head n v = absorbedSupply tail head I v) :
    ∃ W : PC1CutWitness X a, outCut tail head W.set = {a} := by
  classical
  have hv : ExtendedBoundsValid X.undiscountedLower (singleCapUpper a 1) := by
    intro e
    refine ⟨X.undiscountedLower_nonneg e,fun u hu => ?_⟩
    unfold singleCapUpper at hu
    split at hu
    · subst e
      cases hu
      exact X.undiscountedLower_le_one_of_mid (X.pathDecomposition _ _) a ha
    · cases hu
  have hc : ¬ExtendedHoffmanCutCondition tail head X.undiscountedLower
      (singleCapUpper a 1) (absorbedSupply tail head I) := by
    intro hh
    obtain ⟨n,hn⟩ := extendedBoundedTransshipment_of_cut tail head hv
      (absorbedSupply_sum_zero (I := I)) hh
    exact h ⟨n,fun e => (hn.1 e).1,(hn.1 a).2 1 (if_pos rfl),hn.2⟩
  unfold ExtendedHoffmanCutCondition at hc
  push Not at hc
  obtain ⟨S,hf,hh⟩ := hc
  have he (e) (hmem : e ∈ outCut tail head S) : e = a := by
    by_contra h'
    exact hf e hmem (if_neg h')
  have ho : outCut tail head S = {a} := by
    by_cases h0 : outCut tail head S = ∅
    · rw [h0,Finset.sum_empty,zero_sub] at hh
      exact ((not_lt.mpr (absorbedLower_successorClosed_cut X (X.pathDecomposition _ _) hm S h0)) hh).elim
    obtain ⟨e,hmem⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨he e hmem ▸ hmem,he⟩
  refine ⟨⟨S,?_,by rw [ho]; simp,?_⟩,ho⟩
  · rw [ho]
    simp [pc1Upper]
  · rw [ho,Finset.sum_singleton,pc1Upper,if_pos rfl]
    rw [ho,Finset.sum_singleton,singleCapUpper,if_pos rfl] at hh
    simp only [Option.getD_some] at hh ⊢
    omega


end Msverify.K3.Corner

namespace Msverify.K3.CoreCounterexamples.K05
open Vertex Arc

theorem exact_two (n : Arc → ℤ)
    (hl : ∀ a, flow.undiscountedLower a ≤ n a)
    (hd : ∀ v, div tail head n v = absorbedSupply tail head k3 v) :
    n bo = 2 := by
  have hs : flow.undiscountedLower sh1 = 1 := by
    norm_num [K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.undiscountedLower,
      flow,commodity,commodityZ,x1Z,x2Z,x3Z,k3,demand,demandZ,
      K3Instance.e1,K3Instance.e2,K3Instance.c,K3Instance.q,K3Instance.m,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.rho1,K3Instance.rho2]
  have h1 := crossing_identity tail head n ({s,g} : Finset Vertex)
  have h2 := crossing_identity tail head n witnessSet
  simp_rw [hd] at h1 h2
  have hsum : ∑ v ∈ ({s,g} : Finset Vertex), absorbedSupply tail head k3 v = 4 := by
    unfold absorbedSupply
    rw [regime_data.2.2.1]
    decide
  rw [hsum,show outCut tail head {s,g} = {sh1,gb} by decide,
    show inCut tail head {s,g} = ∅ by decide,Finset.sum_empty,Finset.sum_pair (by decide)] at h1
  rw [absorbed_supply_on_witness,witness_cut_arcs.2,witness_cut_arcs.1,
    Finset.sum_singleton,Finset.sum_singleton] at h2
  linarith [hl sh1,hl gb,entering_lower_count.2.2.2.2]

end Msverify.K3.CoreCounterexamples.K05
