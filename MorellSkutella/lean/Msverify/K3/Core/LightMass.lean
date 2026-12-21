/- The retired light-mass argument, with a separate empty case. -/
import Msverify.K3.Core.SingleCap
import Msverify.K3.Core.ForcedFull

namespace Msverify.K3.LightMass

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

noncomputable def R (K : K3Instance tail head) (S : Finset V) : ℤ :=
  (if K.terminal 0 ∈ S then K.q else 0) + (if K.terminal 1 ∈ S then 1 else 0)

noncomputable def gamma (I : K3Instance tail head) (S : Finset V) (L : A → ℤ) :=
  R I S - ∑ a ∈ inCut tail head S, L a

theorem balance (S : Finset V) (hs : I.source ∉ S) (he : outCut tail head S = ∅) :
    ∑ a ∈ inCut tail head S, fractionalT3Carrier X a = (R I S : ℝ) := by
  rw [inCut_sum_of_successor_closed _ _ _ _ he]
  simp_rw [fractionalT3Carrier_div]
  rw [← Int.cast_sum,lowerSupply_sum,if_neg hs,R]
  push_cast
  ring

theorem entry (e : A) (k : ℤ) (hk : 0 < k) (h : k ≤ X.undiscountedLower e)
    (hh : 2 ≤ I.m ∨ I.q = 1 ∧ k ≤ 2) :
    (k : ℝ) - 1 < fractionalT3Carrier X e := by
  have hc : 0 < I.c := I.e2_pos
  have hn := ceilLower_ge_implies_strict hc (show 1 ≤ k by omega) h
  have hg : X.roundedAggregate e = I.c * fractionalT3Carrier X e + X.commodity 2 e := by
    rw [← fractionalT3Carrier_rounded_identity,X.commodity_eq_demand_mul_normalized 2 e]
    rfl
  have hr : X.commodity 2 e ≤ I.c :=
    (X.windows.commodity3_bound e).2.trans I.e3_le_e2
  apply lt_of_mul_lt_mul_left _ hc.le
  rcases hh with hm|⟨hq,hk'⟩
  · have h2 : 2 * I.e3 ≤ I.c := two_e3_le_c_of_two_le_m hm
    linarith [(X.windows.lower_bounds e).2.2,I.rho2_lt_e3,(X.windows.commodity3_bound e).2]
  rw [X.rounded_add_lower_eq_max_of_q_one hq] at hn
  rcases lt_max_iff.mp hn with hh|hh
  · linarith
  -- If B≤1 the first residual offsets the whole weighted advantage.
  by_contra! h0
  have hb' : fractionalT3Carrier X e ≤ 1 := by
    have hk'' : (k:ℝ) ≤ 2 := by exact_mod_cast hk'
    linarith [(mul_le_mul_iff_right₀ hc).mp h0]
  have h1 := X.aggregate_eq_normalized_three e
  have ha := mul_le_mul_of_nonneg_right I.d2_le_d1 (X.normalized_nonneg 1 e)
  have hp := mul_le_mul_of_nonneg_left hb' I.rho1_nonneg
  have hw : I.d1 = I.c + I.rho1 := by
    unfold K3Instance.rho1 K3Instance.e1 K3Instance.c
    rw [hq,Int.cast_one,one_mul]
    ring
  have hu : I.d3 * X.normalized 2 e = X.commodity 2 e :=
    (X.commodity_eq_demand_mul_normalized 2 e).symm
  have hf : fractionalT3Carrier X e = X.normalized 0 e + X.normalized 1 e := by
    rw [fractionalT3Carrier,hq,Int.cast_one,one_mul]
  linarith [congrArg (fun t => t * fractionalT3Carrier X e) hw,
    congrArg (fun t => I.d1 * t) hf]

/-- The strict inequality holds precisely when a positive-lower entry occurs. -/
theorem corrected (S : Finset V) (hs : I.source ∉ S) (he : outCut tail head S = ∅)
    (L : A → ℤ) (hl : ∀ a, 0 ≤ L a) (hu : ∀ a, L a ≤ X.undiscountedLower a)
    (hm : 2 ≤ I.m ∨ I.q = 1 ∧ 0 ≤ gamma I S L) :
    let J := inCut tail head S
    let H := J.filter (fun e => L e ≠ 0)
    let w := ∑ a ∈ J.filter (fun e => L e = 0), fractionalT3Carrier X a
    let b := (gamma I S L : ℝ) + H.card
    w ≤ b ∧ (w < b ↔ H.Nonempty) := by
  let J := inCut tail head S
  let H := J.filter (fun e => L e ≠ 0)
  have hR := balance X S hs he
  have hd := Finset.sum_filter_add_sum_filter_not J (fun e => L e = 0) (fractionalT3Carrier X)
  have hsum : ∑ a ∈ H, L a = ∑ a ∈ J, L a := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨ha,h⟩)
  have hw : ∑ a ∈ H, ((L a : ℝ) - 1) =
      (∑ a ∈ J, L a : ℤ) - (H.card : ℝ) := by
    rw [Finset.sum_sub_distrib,← Int.cast_sum,hsum]
    simp
  have ht (a) (ha : a ∈ H) : (L a : ℝ) - 1 < fractionalT3Carrier X a := by
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp ha
    refine entry X a _ (lt_of_le_of_ne (hl a) (Ne.symm hp)) (hu a) ?_
    rcases hm with hm|⟨hq,hg⟩
    · exact Or.inl hm
    right
    refine ⟨hq,?_⟩
    have hmax : R I S ≤ 2 := by unfold R; split_ifs <;> omega
    have hle : L a ≤ ∑ e ∈ inCut tail head S, L e :=
      Finset.single_le_sum (fun e _ => hl e) hj
    unfold gamma at hg
    omega
  dsimp only
  unfold gamma
  rw [Int.cast_sub]
  change (∑ a ∈ J.filter (fun e => L e = 0), fractionalT3Carrier X a) +
    ∑ a ∈ H, fractionalT3Carrier X a = ∑ a ∈ J, fractionalT3Carrier X a at hd
  rw [show ∑ a ∈ J, fractionalT3Carrier X a = (R I S : ℝ) from hR] at hd
  by_cases hne : H.Nonempty
  · have hk := Finset.sum_lt_sum_of_nonempty hne ht
    exact ⟨by linarith,fun _ => hne,fun _ => by linarith⟩
  · have he' := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he',Finset.sum_empty] at hd hw
    simp only [Finset.card_empty,Nat.cast_zero] at hw
    have hz : (H.card : ℝ) = 0 := by simp [he']
    exact ⟨by linarith,fun h => by exfalso; linarith,fun h => (hne h).elim⟩


end Msverify.K3.LightMass
