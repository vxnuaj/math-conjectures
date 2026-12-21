/- The archived avoidance condition for m = 1. -/
import Msverify.K3.Live.Extension
import Msverify.ExternalInputs.ExternalInputs

namespace Msverify.K3.Extension
open Historical.Rules ExternalInputs

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2))

def Tight (S : Finset V) : Prop :=
  SuccessorClosed tail head S ∧ I.source ∉ S ∧ I.terminal 2 ∈ S ∧
    (∑ a ∈ inCut tail head S, X.undiscountedLower a) = -∑ v ∈ S, absorbedSupply tail head I v

def Bad (a : A) : Prop :=
  X.undiscountedLower a = 0 ∧ ∃ S, Tight X S ∧ a ∈ inCut tail head S

omit [Fintype V] in
theorem entry {S : Finset V} (ht : Tight X S) : ∃ a ∈ inCut tail head S, P.flow a = 1 := by
  by_contra! h
  have he := P.crossing_count S
  have hz : ∑ a ∈ inCut tail head S, P.flow a = 0 :=
    Finset.sum_eq_zero fun a ha => (P.flow_eq_zero_or_one a).resolve_right (h a ha)
  rw [DirectedPath.arcCount, DirectedPath.arcCount,show outCut tail head S = ∅ from ht.1,
    Finset.sum_empty,hz,if_neg ht.2.1,if_pos ht.2.2.1] at he
  omega

theorem not_bad (hm : I.m = 1) {n : A → ℤ} (hn : Supports X P n)
    (a : A) (h : Bad X a) : P.flow a = 0 := by
  obtain ⟨he,S,ht,ha⟩ := h
  have hw := (add_iff X P hm n).mp hn
  have hi := units_of_n_tight tail head _ _ _ S hw.1 ht.1
    (fun e => (hw.2 e).2) ht.2.2.2 a ha
  linarith [(hw.2 a).1,P.flow_nonneg a]

theorem avoidance (hm : I.m = 1) :
    (∃ n, Supports X P n) ↔ ∀ a, Bad X a → P.flow a = 0 := by
  refine ⟨fun ⟨_,hn⟩ => not_bad X P hm hn,fun ha => ?_⟩
  apply (test_iff X P _ (X.discountedLower_nonneg P)
    (fun S hc hs a he => ((X.successor_closed_certificate (X.pathDecomposition _ _) P S hc hs
      ).in_cut_zero a he).discounted_lower_zero)).mpr
  intro S hc
  by_cases hs : I.source ∈ S
  · have h := X.successor_closed_certificate (X.pathDecomposition _ _) P S hc hs
    rw [Finset.sum_eq_zero (fun a he => (h.in_cut_zero a he).discounted_lower_zero)]
    split_ifs <;> linarith [I.one_le_q]
  have hu := absorbedLower_successorClosed_cut X (X.pathDecomposition _ _) hm S hc
  rw [absorbedSupply_sum_of_source_not_mem S hs] at hu
  have hl := Finset.sum_le_sum (s := inCut tail head S)
    (fun a _ => X.discountedLower_le_undiscountedLower P a)
  by_contra! h
  have ht : I.terminal 2 ∈ S := by by_contra h'; rw [if_neg h'] at hu; omega
  rw [if_pos ht] at hu
  have hT : Tight X S := ⟨hc,hs,ht,by rw [absorbedSupply_sum_of_source_not_mem S hs,if_pos ht]; omega⟩
  obtain ⟨a,he,hp⟩ := entry X P hT
  have hh : 0 < X.undiscountedLower a :=
    lt_of_le_of_ne (X.undiscountedLower_nonneg a) (fun e => by
      have := ha a ⟨e.symm,S,hT,he⟩
      omega)
  have hh' : X.discountedLower P a ≤ X.undiscountedLower a - 1 := by
    let f : A → ℤ := fun z => X.undiscountedLower z - 1
    have hn : 0 ≤ f a := by unfold f; omega
    refine (lower_iff X f P a).mpr ⟨hn,?_⟩
    apply (Live.lower_count_iff X hm a _ _ (add_nonneg hn (P.flow_nonneg a))).mp
    unfold f
    omega
  have := eq_of_pointwise_le_of_sum_le (s := inCut tail head S)
    (fun z _ => X.discountedLower_le_undiscountedLower P z) (by omega) a he
  omega

theorem some_path (hm : I.m = 1) : ∃ P, ∃ n, Supports X P n := by
  obtain ⟨W⟩ := exists_absorbedCarrierWitness X (X.pathDecomposition _ _) hm
  exact ⟨W.thirdPath,W.residual,⟨W.residual_nonneg,W.residual_div⟩,fun a =>
    (lower_iff _ _ _ a).mpr ⟨W.residual_nonneg a,W.hard_lower a⟩⟩

noncomputable def allowed (a : A) : ℤ := by
  classical
  exact if Bad X a then 0 else 1

theorem no_cut (hm : I.m = 1) :
    (∃ P n, Supports X P n) ↔ STCutCondition tail head I.source (I.terminal 2) 1 (allowed X) := by
  classical
  have ht := (I.terminal_ne_source 2).symm
  rw [← integralSTFlow_iff_cut tail head ht (show (0:ℤ) ≤ 1 by decide)
    (show ∀ e, 0 ≤ allowed X e by intro e; unfold allowed; split <;> decide)]
  constructor
  · rintro ⟨p,n,h⟩
    refine ⟨p.flow,fun e => ⟨p.flow_nonneg e,?_⟩,fun v => ?_⟩
    · unfold allowed
      split
      · exact (not_bad X p hm h e ‹_›).le
      · exact p.flow_le_one e
    · rw [p.div_flow,endpointBalance_eq_stBalance ht]
  · rintro ⟨f,hf,hd⟩
    obtain ⟨p,hp⟩ := exists_directedPath_eq_integerUnitFlow tail head (I.terminal_ne_source 2)
      I.dag f (fun a => (hf a).1) (fun v => by rw [hd,endpointBalance_eq_stBalance ht])
    refine ⟨p,(avoidance X p hm).mpr (fun a ha => ?_)⟩
    have hu := (hf a).2
    rw [allowed,if_pos ha] at hu
    exact (hp a).symm.trans (hu.antisymm (hf a).1)

theorem tight_mass_exact (hm : I.m = 1) {S : Finset V} (h : Tight X S) :
    I.d3 - I.rho2 * (if I.terminal 1 ∈ S then 1 else 0) < ∑ a ∈ inCut tail head S,
      if X.undiscountedLower a = 0 then 0 else X.commodity 2 a := by
  let E := inCut tail head S
  have ht := h.2.2.2
  rw [absorbedSupply_sum_of_source_not_mem S h.2.1,neg_neg,if_pos h.2.2.1] at ht
  have hl : 0 < ∑ a ∈ E, X.undiscountedLower a := by
    unfold E
    rw [ht]
    split_ifs <;> linarith [I.one_le_q]
  obtain ⟨e,he,hp⟩ : ∃ a ∈ E, 0 < X.undiscountedLower a := by
    by_contra! hz
    exact (not_le.mpr hl) (Finset.sum_nonpos hz)
  let F := fun a => I.e1 * X.normalized 0 a + I.e2 * X.normalized 1 a +
      X.lowerWindow a + (if X.undiscountedLower a = 0 then 0 else X.commodity 2 a)
  have strict (a) (ha : X.undiscountedLower a ≠ 0) :
      (X.undiscountedLower a : ℝ) * I.c < F a := by
    have hlt := (lt_div_iff₀ (show 0 < I.c from I.e2_pos)).mp
      (X.undiscountedLower_lt (X.pathDecomposition _ _) a ha)
    rw [K3FractionalFlow.roundedAggregate] at hlt
    unfold F
    rw [if_neg ha]
    linarith
  have hs : ∑ a ∈ E, (X.undiscountedLower a : ℝ) * I.c < ∑ a ∈ E, F a := by
    refine Finset.sum_lt_sum ?_ ⟨e,he,strict e hp.ne'⟩
    intro a _
    by_cases ha : X.undiscountedLower a = 0
    · unfold F
      rw [if_pos ha,ha,Int.cast_zero,zero_mul,add_zero]
      exact add_nonneg (add_nonneg
        (mul_nonneg I.e1_pos.le (X.normalized_nonneg _ _))
        (mul_nonneg I.e2_pos.le (X.normalized_nonneg _ _))) (X.windows.lower_bounds a).1
    exact (strict a ha).le
  unfold E F at hs
  rw [← Finset.sum_mul,← Int.cast_sum,ht,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    X.normalized_inCut_sum 0 S h.1 h.2.1,X.normalized_inCut_sum 1 S h.1 h.2.1] at hs
  have hw := X.lowerWindow_inCut_sum_le (X.pathDecomposition _ _) S h.1 h.2.1
  have hc := (Live.scale hm).1
  change I.e2 = I.d3 at hc
  unfold K3Instance.e1 K3Instance.c at hs
  split_ifs at hs hw ⊢ <;> push_cast at hs <;> linarith [I.rho2_nonneg]


theorem tight_mass (hm : I.m = 1) {S : Finset V} (h : Tight X S) :
    I.d3 - I.rho2 < ∑ a ∈ inCut tail head S,
      if X.undiscountedLower a = 0 then 0 else X.commodity 2 a := by
  have ht := tight_mass_exact X hm h
  split_ifs at ht <;> linarith [I.rho2_nonneg]

theorem tight_entry (hm : I.m = 1) {S : Finset V} (h : Tight X S) :
    I.terminal 1 ∈ S ∧ ∃ a ∈ inCut tail head S,
      0 < X.undiscountedLower a ∧ 0 < X.commodity 2 a ∧
      0 < X.commodity 0 a + X.commodity 1 a := by
  have ht := tight_mass_exact X hm h
  have h2 : I.terminal 1 ∈ S := by
    by_contra h'
    rw [if_neg h',mul_zero,sub_zero] at ht
    have he := X.commodity_inCut_sum 2 S h.1 h.2.1
    rw [if_pos h.2.2.1] at he
    change _ = I.d3 at he
    refine (not_le.mpr ht) (le_trans ?_ he.le)
    apply Finset.sum_le_sum
    intro a _
    split
    · exact X.nonneg _ _
    · exact le_rfl
  refine ⟨h2,?_⟩
  by_contra! hf
  apply not_le.mpr (tight_mass X hm h)
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  refine le_trans (Finset.sum_nonpos ?_) (sub_nonneg.mpr hr.le)
  intro a ha
  split_ifs with h0
  · exact le_rfl
  by_contra! hp
  have hl := lt_of_le_of_ne (X.undiscountedLower_nonneg a) (Ne.symm h0)
  have hb := hf a ha hl hp
  have hu := (X.windows.lower_support a h0).2.2.1
  have h1 : (1 : ℝ) ≤ X.undiscountedLower a := by exact_mod_cast (show 1 ≤ X.undiscountedLower a by omega)
  have hgt := (lt_div_iff₀ (show 0 < I.c from I.e2_pos)).mp (h1.trans_lt hu)
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three] at hgt
  linarith [(X.windows.commodity3_bound a).2,(show I.e3 ≤ I.c from I.e3_le_e2)]


end Msverify.K3.Extension

namespace Msverify.K3.Extension.SharedEntry
open Historical.Parallel Historical.Parallel.Vertex Historical.Parallel.Arc

def d : Commodity3 → ℤ
  | ⟨0,_⟩ => 6
  | ⟨1,_⟩ => 5
  | ⟨2,_⟩ => 3
def G := graph 3 d (by decide) (by decide)
noncomputable def flow : K3FractionalFlow tail head G :=
  split (fun j => if j = 2 then 2 else 9) 20 (by decide) (by decide) (by decide)
def S : Finset Vertex := {u,dst 0,dst 1,dst 2}

theorem constants : G.m = 1 ∧ G.q = 2 := by
  norm_num [G,graph,d,K3Instance.m,K3Instance.q,K3Instance.e2,K3Instance.d1,
    K3Instance.d2,K3Instance.d3]

theorem values (i : Fin 3) :
    flow.undiscountedLower (lane i) = if i = 2 then 0 else 2 := by
  fin_cases i <;>
    simp [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
      show (⟨2,by decide⟩:Fin 3) = 2 from rfl,flow,G,graph,d,split,input,K3FractionalFlow.undiscountedLower,
      K3FractionalFlow.lowerWindow,K3FractionalFlow.roundedAggregate,K3FractionalFlow.normalized,
      K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,
      K3Instance.c,K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.m,K3Instance.q] <;> norm_num

theorem shared_failure :
    Tight flow S ∧ (∀ i, 0 < flow.commodity i (lane 2)) ∧ Bad flow (lane 2) ∧
    ¬(∃ n, Supports flow (path 2 2) n) ∧ ∃ P n, Supports flow P n := by
  have he : inCut (tail (n := 3)) head S = {lane 0,lane 1,lane 2} := by decide
  have ht : Tight flow S := by
    refine ⟨by unfold SuccessorClosed; decide,by decide,by decide,?_⟩
    rw [absorbedSupply_sum_of_source_not_mem _ (by decide),constants.2,he,
      Finset.sum_insert (by decide),Finset.sum_pair (by decide),values,values,values]
    decide
  have hb : Bad flow (lane 2) := ⟨by rw [values]; decide,S,ht,by rw [he]; decide⟩
  refine ⟨ht,?_,hb,?_,some_path flow constants.1⟩
  · intro i
    fin_cases i <;> norm_num [flow,split,input,d]
  · intro h
    exact (show (path (n := 3) 2 2).flow (lane 2) ≠ 0 by decide)
      ((avoidance flow _ constants.1).mp h _ hb)

end Msverify.K3.Extension.SharedEntry
