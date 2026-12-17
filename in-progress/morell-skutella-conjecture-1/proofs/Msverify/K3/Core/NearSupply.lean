/- Recover both lower systems, FINAL-CAP, K36 and K37 by a single
rounding around the load after removing the first residual. -/
import Msverify.K3.Core.SimultaneousCaps
import Msverify.Foundations.Certificates

namespace Msverify.K3.Caps

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

omit [DecidableEq A] in
/-- Rounding with prescribed integer divergence. Closeness of cut sums
suffices. The strict one-unit gap cannot be relaxed in general. -/
theorem near (z : A → ℝ) (b : V → ℤ) (hb : ∑ v, b v = 0)
    (h : ∀ S : Finset V, (∑ v ∈ S, b v : ℤ) < ∑ v ∈ S, div tail head z v + (1 : ℝ)) :
    ∃ N : A → ℤ, (∀ a, ⌊z a⌋ ≤ N a ∧ N a ≤ ⌈z a⌉) ∧ ∀ v, div tail head N v = b v := by
  apply boundedTransshipment_of_cut tail head (fun a => Int.floor_le_ceil (z a)) hb
  intro S
  have H := h S
  rw [crossing_identity] at H
  have hout : ∑ a ∈ outCut tail head S, z a ≤ ∑ a ∈ outCut tail head S, (⌈z a⌉ : ℝ) :=
    Finset.sum_le_sum fun a _ => Int.le_ceil _
  have hin : ∑ a ∈ inCut tail head S, (⌊z a⌋ : ℝ) ≤ ∑ a ∈ inCut tail head S, z a :=
    Finset.sum_le_sum fun a _ => Int.floor_le _
  apply Int.lt_add_one_iff.mp
  have ht := H.trans_le (add_le_add_left (sub_le_sub hout hin) (1 : ℝ))
  exact_mod_cast ht

theorem strict_example :
    let f : Unit → Bool := fun _ => false
    let g : Unit → Bool := fun _ => true
    let b : Bool → ℤ := fun v => if v then -1 else 1
    let z : Unit → ℝ := fun _ => 2
    (∑ v, b v = 0) ∧
    (∀ S : Finset Bool, (∑ v ∈ S, b v : ℤ) ≤ ∑ v ∈ S, div f g z v + (1 : ℝ)) ∧
    ¬ ∃ N : Unit → ℤ, (∀ a, ⌊z a⌋ ≤ N a ∧ N a ≤ ⌈z a⌉) ∧ ∀ v, div f g N v = b v := by
  dsimp only
  refine ⟨by decide,?_,?_⟩
  · intro S
    have hs : S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false,true} := by revert S; decide
    rcases hs with rfl|rfl|rfl|rfl <;> norm_num [div,Finset.filter_true_of_mem]
  · rintro ⟨N,h,hb⟩
    specialize h ()
    specialize hb false
    have hn : N () = 1 := by simpa [div] using hb
    rw [hn] at h
    norm_num at h

variable (X : K3FractionalFlow tail head I)

noncomputable def z (a : A) : ℝ :=
  (X.aggregate a - I.rho1 * X.normalized 0 a) / I.c

theorem cut_eq (S : Finset V) :
    (∑ v ∈ S, div tail head (z X) v) * I.c =
    ((∑ a ∈ outCut tail head S, X.aggregate a) - ∑ a ∈ inCut tail head S, X.aggregate a) -
    I.rho1 * ((if I.source ∈ S then (1 : ℝ) else 0) - if I.terminal 0 ∈ S then 1 else 0) := by
  have he : (∑ v ∈ S, div tail head (X.normalized 0) v) =
      (if I.source ∈ S then (1 : ℝ) else 0) - if I.terminal 0 ∈ S then 1 else 0 := by
    simp_rw [X.div_normalized]
    exact sum_realEndpointBalance _ _ _ _
  rw [crossing_identity] at he
  rw [crossing_identity,← he]
  unfold z
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hc : 0 < I.c := I.e2_pos
  field_simp
  ring

theorem rows (a : A) :
    0 ≤ X.undiscountedLower a ∧ X.undiscountedLower a ≤ ⌊z X a⌋ ∧
    (X.Thin a → ⌈z X a⌉ ≤ 1) ∧ (X.Mid a → ⌈z X a⌉ ≤ 2) ∧
    (X.aggregate a = 0 → z X a = 0) := by
  have hc : 0 < I.c := I.e2_pos
  have hu : z X a ≤ X.aggregate a / I.c :=
    div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg I.rho1_nonneg
      (X.normalized_nonneg 0 a))) hc.le
  have hn : 0 ≤ z X a := div_nonneg
    (sub_nonneg.mpr (X.windows.demand1_component a)) hc.le
  refine ⟨X.undiscountedLower_nonneg a,Int.le_floor.mpr ?_,fun ht => Int.ceil_le.mpr ?_,
    fun hm => Int.ceil_le.mpr ?_,fun h0 => ?_⟩
  · by_cases h : X.undiscountedLower a = 0
    · simpa [h] using hn
    exact ((X.windows.lower_support a h).2.2.2).le
  · rw [Int.cast_one]
    exact hu.trans ((div_le_iff₀ hc).mpr (by rw [one_mul]; exact le_trans (le_of_lt ht) I.e3_le_e2))
  · push_cast
    exact hu.trans ((div_le_iff₀ hc).mpr (hm.2.trans I.d2_lt_two_c).le)
  · rw [h0,zero_div] at hu
    exact le_antisymm hu hn

noncomputable def supply (tail head : A → V) (K : K3Instance tail head) : V → ℤ :=
  if K.m = 1 then absorbedSupply tail head K else lowerSupply tail head K

theorem close (S : Finset V) :
    (∑ v ∈ S, supply tail head I v : ℤ) < ∑ v ∈ S, div tail head (z X) v + (1 : ℝ) := by
  have hc : 0 < I.c := I.e2_pos
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  have hm : 1 ≤ I.m := I.one_le_m
  have h3 : I.d3 ≤ I.c := I.e3_le_e2
  have he := cut_eq X S
  rw [← mul_lt_mul_iff_left₀ hc,add_mul,he]
  unfold supply
  by_cases h : I.m = 1
  · rw [if_pos h,X.aggregate_cut_eq_absorbed_residuals h]
    split_ifs <;> linarith [I.rho2_nonneg]
  · have h2 : (2 : ℝ) ≤ I.m := by exact_mod_cast (show 2 ≤ I.m by omega)
    have hc2 : 2 * I.d3 ≤ I.c := mul_le_mul_of_nonneg_right h2 I.d3_pos.le
    rw [if_neg h,X.aggregate_cut_eq_lower_residuals]
    split_ifs <;> linarith [I.rho2_nonneg,I.d3_pos]

/-- Every multiplier pair. The hard lowers, thin cap one, mid cap two,
support and floor/ceiling bounds hold on the same carrier. -/
theorem simultaneous :
    ∃ C : SimultaneousCappedCarrier X (supply tail head I) 1 2,
      (∀ a, ⌊z X a⌋ ≤ C.carrier a ∧ C.carrier a ≤ ⌈z X a⌉) ∧
      (∀ a, X.aggregate a = 0 → C.carrier a = 0) := by
  have hb : ∑ v, supply tail head I v = 0 := by
    unfold supply
    split
    · exact absorbedSupply_sum_zero
    · exact lowerSupply_sum_zero
  obtain ⟨N,hN,hdiv⟩ := near (z X) (supply tail head I) hb (close X)
  have hl (a) := (rows X a).2.1.trans (hN a).1
  let C : SimultaneousCappedCarrier X (supply tail head I) 1 2 :=
    ⟨N,fun a => (rows X a).1.trans (hl a),hl,
      fun a ha => (hN a).2.trans ((rows X a).2.2.1 ha),
      fun a ha => (hN a).2.trans ((rows X a).2.2.2.1 ha),hdiv⟩
  refine ⟨C,hN,fun a ha => ?_⟩
  have H := hN a
  rw [(rows X a).2.2.2.2 ha,Int.floor_zero,Int.ceil_zero] at H
  exact le_antisymm H.2 H.1

theorem ordinary (hm : 2 ≤ I.m) :
    ∃ C : SimultaneousCappedCarrier X (lowerSupply tail head I) 1 2,
      (∀ a, ⌊z X a⌋ ≤ C.carrier a ∧ C.carrier a ≤ ⌈z X a⌉) ∧
      (∀ a, X.aggregate a = 0 → C.carrier a = 0) := by
  have H := simultaneous X
  rwa [supply,if_neg (show I.m ≠ 1 by omega)] at H

theorem absorbed (hm : I.m = 1) :
    ∃ C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2,
      (∀ a, ⌊z X a⌋ ≤ C.carrier a ∧ C.carrier a ≤ ⌈z X a⌉) ∧
      (∀ a, X.aggregate a = 0 → C.carrier a = 0) := by
  have H := simultaneous X
  rwa [supply,if_pos hm] at H


/-- K01, with one supported carrier for the hard lower and every path discount. -/
theorem all_discounts (hm : 2 ≤ I.m) :
    ∃ C : SimultaneousCappedCarrier X (lowerSupply tail head I) 1 2,
      ∀ P : DirectedPath tail head I.source (I.terminal 2), ∀ a,
        X.discountedLower P a ≤ C.carrier a := by
  obtain ⟨C,_⟩ := ordinary X hm
  exact ⟨C,fun P a => (X.discountedLower_le_undiscountedLower P a).trans (C.lower a)⟩

/-- K02 with the same rounded absorbed carrier and an extracted third path.
The path is not required to traverse every doubled mid. -/
theorem extract (hm : I.m = 1) :
    ∃ C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2,
      (∀ a, ⌊z X a⌋ ≤ C.carrier a ∧ C.carrier a ≤ ⌈z X a⌉) ∧
      ∃ W : AbsorbedCarrierWitness X, W.absorbed = C.carrier := by
  obtain ⟨C,hC,_⟩ := absorbed X hm
  have hflow : IntegralMultiflow tail head I.source I.terminal (absorbedUnitDemand I) C.carrier :=
    ⟨C.nonneg, fun v => (C.divergence v).trans (absorbedSupply_eq_intMultiflowBalance _)⟩
  obtain ⟨P,hP⟩ := exists_positive_directedPath tail head I.dag
    (absorbedUnitDemand_pos (I := I)) I.terminal_ne_source hflow 2
  let n := subtractPath tail head C.carrier P
  have hn (v) : div tail head n v = lowerSupply tail head I v := by
    unfold n
    rw [div_subtractPath,C.divergence,absorbedSupply_sub_third]
  have hw (a) : X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) := by
    have h := undiscountedLower_mul_c_ge X C.lower a
    have he : I.e3 = I.c := by simp [K3Instance.c,K3Instance.e2,K3Instance.e3,hm]
    unfold n subtractPath
    rw [Int.cast_sub,he]
    linarith
  exact ⟨C,hC,⟨C.carrier,C.nonneg,C.lower,C.divergence,P,hP,n,rfl,
    subtractPath_nonneg tail head C.nonneg P hP,hn,hw⟩,rfl⟩


end Msverify.K3.Caps
