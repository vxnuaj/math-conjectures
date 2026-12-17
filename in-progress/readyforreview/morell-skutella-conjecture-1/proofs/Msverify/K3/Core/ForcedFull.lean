/- K44. A designated unit cap in the ordinary regime. -/
import Msverify.K3.Core.CutBudget
import Msverify.K3.Core.OpenFaces

namespace Msverify.K3.ForcedFull

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

noncomputable def weight (K : K3Instance tail head) := K.c + K.rho2 / 2
noncomputable def mass (a : A) := X.aggregate a - (I.d1 - I.d2) * X.normalized 0 a

omit [Fintype V] in
theorem mass_eq (a : A) :
    mass X a = I.d2 * (X.normalized 0 a + X.normalized 1 a) + X.commodity 2 a := by
  rw [mass,K3FractionalFlow.aggregate,Fin.sum_univ_three,X.commodity_eq_demand_mul_normalized 0,
    X.commodity_eq_demand_mul_normalized 1]
  unfold K3Instance.d1 K3Instance.d2
  ring

theorem mass_le (a : A) : mass X a ≤ X.aggregate a :=
  sub_le_self _ (mul_nonneg (sub_nonneg.mpr I.d2_le_d1) (X.normalized_nonneg 0 a))

theorem local_bound (hm : 2 ≤ I.m) (hq : I.q = 1) (a : A) :
    weight I * (X.undiscountedLower a : ℝ) ≤ mass X a := by
  have hc : 0 < I.c := I.e2_pos
  have hr := I.rho2_nonneg
  have he := I.d2_eq_c_add_rho2
  have hd : I.d1 = I.c + I.rho1 := by
    unfold K3Instance.rho1 K3Instance.e1 K3Instance.c
    rw [hq,Int.cast_one,one_mul]
    ring
  have h3 : 2 * I.e3 ≤ I.c := two_e3_le_c_of_two_le_m hm
  have hX : X.roundedAggregate a =
      I.c * (X.normalized 0 a + X.normalized 1 a) + X.commodity 2 a := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    push_cast
    ring
  have hx := (X.windows.commodity3_bound a).2
  have hp := (X.windows.normalized_bounds 0 a).2
  have hp' := (X.windows.normalized_bounds 1 a).2
  have hup : X.roundedAggregate a + X.lowerWindow a < 3 * I.c := by
    linarith [(X.windows.lower_bounds a).2.2,I.rho2_lt_e3,
      mul_le_mul_of_nonneg_left (add_le_add hp hp') hc.le]
  by_cases h0 : X.undiscountedLower a = 0
  · rw [h0,Int.cast_zero,mul_zero,mass_eq]
    exact add_nonneg (mul_nonneg I.d2_pos.le (add_nonneg (X.normalized_nonneg _ _)
      (X.normalized_nonneg _ _))) (X.nonneg _ _)
  have hg := (lt_div_iff₀ hc).mp (X.windows.lower_support a h0).1
  have h1 : (1:ℝ) ≤ X.undiscountedLower a := by
    have hnn := X.undiscountedLower_nonneg a
    exact_mod_cast (show 1 ≤ X.undiscountedLower a by omega)
  have h2 : (X.undiscountedLower a : ℝ) ≤ 2 := by
    have h : (X.undiscountedLower a : ℝ) < 3 :=
      (mul_lt_mul_iff_left₀ hc).mp (hg.trans hup)
    have ht : X.undiscountedLower a < 3 := by exact_mod_cast h
    exact_mod_cast (show X.undiscountedLower a ≤ 2 by omega)
  rw [X.rounded_add_lower_eq_max_of_q_one hq] at hg
  unfold weight
  rcases lt_max_iff.mp hg with h|h
  · have hB : (X.undiscountedLower a : ℝ) / 2 ≤ X.normalized 0 a + X.normalized 1 a := by
      apply le_of_mul_le_mul_left _ hc
      linarith [mul_le_mul_of_nonneg_left h1 hc.le]
    rw [mass_eq,he]
    linarith [mul_le_mul_of_nonneg_left hB hr]
  · unfold mass
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr I.d2_le_d1),
      mul_le_mul_of_nonneg_left h2 hr]

theorem mass_cut (hq : I.q = 1) (S : Finset V) :
    ∑ v ∈ S, div tail head (mass X) v =
      I.d2 * (∑ v ∈ S, lowerSupply tail head I v : ℤ) +
        I.d3 * ((if I.source ∈ S then 1 else 0) - if I.terminal 2 ∈ S then 1 else 0) := by
  have hp : ∑ v ∈ S, div tail head (X.normalized 0) v =
      (if I.source ∈ S then (1:ℝ) else 0) - if I.terminal 0 ∈ S then 1 else 0 := by
    simp_rw [X.div_normalized]
    exact sum_realEndpointBalance _ _ _ _
  rw [crossing_identity] at hp ⊢
  unfold mass
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
  have h := X.aggregate_cut_identity S
  rw [lowerSupply_sum,hq]
  split_ifs at * <;> push_cast <;> linarith [congrArg (fun z => (I.d1-I.d2)*z) hp]

noncomputable def limit (a e : A) : ExtendedUpper := by
  classical
  exact if X.Thin e ∨ e = a then some 1 else none

theorem one_cap (hm : 2 ≤ I.m) (hq : I.q = 1) (a : A) (ha : X.aggregate a < I.d2) :
    ∃ C : ThinCappedCarrier X (lowerSupply tail head I), C.carrier a ≤ 1 := by
  classical
  let excess : A → ℝ := fun e => if e = a then I.rho2 / 2 else 0
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  have hd : 2 * I.d3 ≤ I.c := two_e3_le_c_of_two_le_m hm
  have he : I.d3 ≤ I.c := I.e3_le_e2
  have hw : 0 < weight I := by
    unfold weight
    linarith [I.d3_pos,I.rho2_nonneg]
  have hv : ExtendedBoundsValid X.undiscountedLower (limit X a) := by
    intro e
    refine ⟨X.undiscountedLower_nonneg e,fun u hu => ?_⟩
    unfold limit at hu
    split_ifs at hu with h
    cases hu
    by_cases ht : X.Thin e
    · rw [X.windows.thin_lower_zero _ ht]
      decide
    have hej := h.resolve_left ht
    exact X.undiscountedLower_le_one_of_mid (X.pathDecomposition _ _) e
      ⟨le_of_not_gt ht,hej.symm ▸ ha⟩
  have hu (e : A) (u : ℤ) (he' : limit X a e = some u) :
      mass X e ≤ weight I * u + excess e := by
    unfold limit at he'
    split_ifs at he' with h
    cases he'
    apply (mass_le X e).trans
    simp only [weight,Int.cast_one,mul_one,excess]
    by_cases hij : e = a
    · rw [if_pos hij,hij]
      linarith [I.d2_eq_c_add_rho2]
    rw [if_neg hij]
    have ht : X.aggregate e < I.d3 := h.resolve_right hij
    linarith [I.rho2_nonneg]
  have hg (S : Finset V) :
      weight I * (∑ v ∈ S, lowerSupply tail head I v : ℤ) +
        ∑ e ∈ outCut tail head S, excess e <
      ∑ v ∈ S, div tail head (mass X) v + weight I := by
    have hsum : ∑ e ∈ outCut tail head S, excess e ≤ I.rho2 / 2 := by
      simp only [excess,Finset.sum_ite_eq']
      split <;> linarith [I.rho2_nonneg]
    have hb : (-2:ℝ) ≤ (∑ v ∈ S, lowerSupply tail head I v : ℤ) := by
      rw [lowerSupply_sum,hq]
      split_ifs <;> norm_num
    have ht : (-1:ℝ) ≤ ((if I.source ∈ S then 1 else 0) -
        if I.terminal 2 ∈ S then 1 else 0) := by split_ifs <;> norm_num
    rw [mass_cut X hq, I.d2_eq_c_add_rho2]
    unfold weight
    linarith [mul_le_mul_of_nonneg_left hb I.rho2_nonneg,
      mul_le_mul_of_nonneg_left ht I.d3_pos.le]
  obtain ⟨n,hn,hb⟩ := Caps.budget hv lowerSupply_sum_zero (mass X) excess hw
    (local_bound X hm hq) hu hg
  exact ⟨⟨n,fun e => (X.undiscountedLower_nonneg e).trans (hn e).1,
    fun e => (hn e).1,fun e ht => (hn e).2 1 (by simp [limit,ht]),hb⟩,
    (hn a).2 1 (by simp [limit])⟩

theorem avoid_full (hm : 2 ≤ I.m) (a : A) (ha : X.aggregate a < I.d2) :
    ∃ C : ThinCappedCarrier X (lowerSupply tail head I), C.carrier a ≤ I.q := by
  by_cases hq : I.q = 1
  · rw [hq]
    exact one_cap X hm hq a ha
  obtain ⟨C,_⟩ := Caps.ordinary X hm
  refine ⟨⟨C.carrier,C.nonneg,C.lower,C.thin_cap,C.divergence⟩,?_⟩
  change C.carrier a ≤ I.q
  have := I.one_le_q
  by_cases ht : X.Thin a
  · exact (C.thin_cap a ht).trans I.one_le_q
  · exact (C.mid_cap a ⟨le_of_not_gt ht,ha⟩).trans (by omega)

theorem safety (hm : 2 ≤ I.m) (a : A) (hf : OrdinaryForcedFullAt X a) :
    I.d2 ≤ X.aggregate a := by
  by_contra! h
  obtain ⟨C,hC⟩ := avoid_full X hm a h
  rw [hf.2 C] at hC
  omega

theorem k44 : K44ForcedFullSafety X := fun _ _ hm => safety X hm


end Msverify.K3.ForcedFull
