/- Supported rounding for the shifted box at every m=q=1 instance. -/
import Msverify.K3.Q2.EntryCount
import Msverify.K3.Q2.LowerThreeAnchor
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.Q2.EntryCount
open Foundation

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

noncomputable def center (r : ℝ) (a : A) :=
  X.normalized 0 a + X.normalized 1 a + r * X.normalized 2 a

theorem center_gap (hq : I.q = 1) {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (S : Finset V) :
    (∑ v ∈ S, lowerSupply tail head I v : ℤ) <
      ∑ v ∈ S, div tail head (center X r) v + (1 : ℝ) := by
  have hd (v) : div tail head (center X r) v =
      realEndpointBalance I.source (I.terminal 0) 1 v +
      realEndpointBalance I.source (I.terminal 1) 1 v +
      r * realEndpointBalance I.source (I.terminal 2) 1 v := by
    rw [← X.div_normalized 0,← X.div_normalized 1,← X.div_normalized 2]
    simp only [center,div,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  simp_rw [hd]
  rw [lowerSupply_sum,hq,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    sum_realEndpointBalance,sum_realEndpointBalance,sum_realEndpointBalance]
  split_ifs <;> push_cast <;> linarith

omit [Fintype V] in
theorem mass (a : A) : X.aggregate a =
    I.d1 * X.normalized 0 a + I.d2 * X.normalized 1 a + I.d3 * X.normalized 2 a := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three,X.commodity_eq_demand_mul_normalized 0,
    X.commodity_eq_demand_mul_normalized 1,X.commodity_eq_demand_mul_normalized 2]
  rfl

theorem center_bounds (r : ℝ) (hr : I.rho2 ≤ I.d2 * r) (hu : I.d2 * r ≤ I.d3) (a : A) :
    I.d2 * center X r a ≤ X.aggregate a ∧
    X.aggregate a ≤ I.d2 * center X r a + (I.d1 - I.d2) + (I.d3 - I.rho2) := by
  have hA := mul_nonneg (sub_nonneg.mpr I.d2_le_d1) (X.normalized_nonneg 0 a)
  have hB := mul_nonneg (sub_nonneg.mpr hu) (X.normalized_nonneg 2 a)
  have hp := X.normalized_le_one (X.pathDecomposition _ _) 0 a
  have hq := X.normalized_le_one (X.pathDecomposition _ _) 2 a
  have hC := mul_nonneg (sub_nonneg.mpr I.d2_le_d1) (sub_nonneg.mpr hp)
  have hD := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hq)
  unfold center
  rw [mass]
  constructor <;> linarith

theorem lower_center (hm : I.m = 1) (hq : I.q = 1) (r : ℝ)
    (hr : I.rho2 ≤ I.d2 * r) (hu : I.d2 * r ≤ I.d3) (a : A) :
    (shiftedLower X a : ℝ) ≤ center X r a := by
  have hdec := X.pathDecomposition tail head
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (I.rho2_nonneg.trans hr) I.d2_pos
  have hz : X.normalized 0 a + X.normalized 1 a ≤ center X r a :=
    le_add_of_nonneg_right (mul_nonneg hr0 (X.normalized_nonneg 2 a))
  have hn := (add_nonneg (X.normalized_nonneg 0 a) (X.normalized_nonneg 1 a)).trans hz
  by_cases h : X.undiscountedLower a ≤ 1
  · have he : shiftedLower X a = 0 := by unfold shiftedLower; omega
    simpa [he] using hn
  have hp : 0 < X.undiscountedLower a := by omega
  have ht := X.q1Target_le_three hdec hm hq a hp
  have hcast := X.q1Target_cast a hp
  have H := (center_bounds X r hr hu a).2
  have hd := I.d2_eq_c_add_rho2
  have h3 := I.c_eq_d3_of_m_eq_one hm
  rcases (show X.undiscountedLower a = 2 ∨ X.undiscountedLower a = 3 by omega) with h2|h2
  · have hL := (X.windows.lower_support a (ne_of_gt hp)).1
    rw [h2] at hL
    norm_num at hL
    have h' := (lt_div_iff₀ (show 0 < I.c from I.e2_pos)).mp hL
    rw [X.rounded_add_lower_eq_max_of_q_one hq] at h'
    norm_num [shiftedLower,h2]
    rcases lt_max_iff.mp h' with hl | hl
    · rw [X.roundedAggregate_eq_rounded] at hl
      unfold FoundationWindow.rounded at hl
      rw [hq] at hl
      have hx : X.commodity 2 a ≤ I.c := h3.symm ▸ (X.windows.commodity3_bound a).2
      apply le_trans _ hz
      apply le_of_mul_le_mul_left _ (show 0 < I.c from I.e2_pos)
      norm_num at hl
      linarith
    · apply le_of_mul_le_mul_left _ I.d2_pos
      linarith [I.d1_eq_c_add_rho1_of_q_eq_one hq,I.rho2_nonneg]
  · have hg := LowerThreeAnchor.lower_three_aggregate_gt_total_sub_rho2 X hdec hm hq a h2
    norm_num [shiftedLower,h2]
    apply le_of_mul_le_mul_left _ I.d2_pos
    linarith

/-- In particular r = ρ₂ / d₂ always works, including the closed face ρ₂ = 0. -/
theorem rounded (hm : I.m = 1) (hq : I.q = 1) (r : ℝ)
    (hr : I.rho2 ≤ I.d2 * r) (hu : I.d2 * r ≤ I.d3) (h1 : r < 1) :
    ∃ n, ShiftedResidualFeasible X n ∧
      (∀ a, ⌊center X r a⌋ ≤ n a ∧ n a ≤ ⌈center X r a⌉) ∧
      ∀ a, X.aggregate a = 0 → n a = 0 := by
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right (I.rho2_nonneg.trans hr) I.d2_pos
  obtain ⟨n,hn,hd⟩ := Caps.near (center X r) (lowerSupply tail head I) lowerSupply_sum_zero
    (center_gap X hq hr0 h1)
  have hl (a) : shiftedLower X a ≤ n a :=
    (Int.le_floor.mpr (lower_center X hm hq r hr hu a)).trans (hn a).1
  have hb (a) := (center_bounds X r hr hu a).1
  have hone (a) (ha : X.aggregate a < I.d2) : n a ≤ 1 := by
    apply (hn a).2.trans
    apply Int.ceil_le.mpr
    norm_num
    apply le_of_mul_le_mul_left _ I.d2_pos
    rw [mul_one]
    exact (hb a).trans ha.le
  refine ⟨n,⟨fun a => ⟨hl a,?_⟩,hd⟩,hn,?_⟩
  · intro u h
    unfold shiftedResidualUpper simultaneousCapUpper at h
    split_ifs at h with ht hmid
    · cases h
      exact hone a (ht.trans_le I.d3_le_d2)
    · cases h
      exact hone a hmid.2
  · intro a ha
    apply le_antisymm _ ((shiftedLower_nonneg X a).trans (hl a))
    apply (hn a).2.trans
    apply Int.ceil_le.mpr
    rw [Int.cast_zero]
    apply le_of_mul_le_mul_left _ I.d2_pos
    rw [mul_zero]
    exact (hb a).trans_eq ha

theorem supported_shifted (hm : I.m = 1) (hq : I.q = 1) :
    ∃ n, ShiftedResidualFeasible X n ∧
      (∀ a, ⌊center X (I.rho2 / I.d2) a⌋ ≤ n a ∧ n a ≤ ⌈center X (I.rho2 / I.d2) a⌉) ∧
      ∀ a, X.aggregate a = 0 → n a = 0 := by
  have h : I.d2 * (I.rho2 / I.d2) = I.rho2 := mul_div_cancel₀ _ I.d2_pos.ne'
  have hs : I.rho2 < I.d3 := I.rho2_lt_e3
  exact rounded X hm hq _ h.ge (h.le.trans hs.le)
    ((div_lt_one I.d2_pos).mpr (hs.trans_le I.d3_le_d2))


theorem entry_count (hm : I.m = 1) (hq : I.q = 1)
    (S : Finset V) (hf : FiniteCap X S) :
    baselineDeficit X S ≤
      (((inCut tail head S).filter fun a => 1 ≤ X.undiscountedLower a).card : ℤ) := by
  obtain ⟨n,⟨hn,hd⟩,_⟩ := supported_shifted X hm hq
  have hi := Finset.sum_le_sum (s := inCut tail head S) (fun a _ => (hn a).1)
  have ho : ∑ a ∈ outCut tail head S, n a ≤ ∑ _a ∈ outCut tail head S, (1 : ℤ) := by
    apply Finset.sum_le_sum
    intro a ha
    refine (hn a).2 _ ?_
    unfold shiftedResidualUpper simultaneousCapUpper
    rcases hf a ha with h|h
    · rw [if_pos h]
    · rw [if_pos h]
      split <;> rfl
  have he := crossing_identity tail head n S
  simp_rw [hd] at he
  have hc : (thinExits X S).card + (midExits X S).card = (outCut tail head S).card := by
    rw [← Finset.card_union_of_disjoint (thinExits_disjoint_midExits X S),
      thinExits_union_midExits X S hf]
  rw [← sum_shiftedLower_eq_lower_sub_positiveEntries] at hi
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at ho
  unfold baselineDeficit
  omega


theorem both_bounds (h : MQOne I) (S : Finset V) (hf : FiniteCap X S) :
    baselineDeficit X S ≤ min
      (((inCut tail head S).filter fun a => 1 ≤ X.undiscountedLower a).card : ℤ)
      (((midExits X S).card : ℤ) + (if I.terminal 2 ∈ S then 1 else 0) -
        (if I.source ∈ S then 1 else 0)) :=
  le_min (entry_count X h.1 h.2 S hf)
    (finiteCap_deficit_bound_graph X (X.pathDecomposition _ _) h S hf)

theorem fixed_path (P : DirectedPath tail head I.source (I.terminal 2)) :
    (∃ N, CarrierPathFeasible X P N) ↔
      ∀ S : Finset V, FiniteCap X S → baselineDeficit X S ≤ relief X P S :=
  (carrierPath_exists_iff_residual_exists X P).trans
    (residual_exists_iff_all_finite_relief X (X.pathDecomposition _ _) P)


end Msverify.K3.Q2.EntryCount
