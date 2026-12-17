/- A direct three-demand reduction with a single kind of possible lower violation.
   No ordinary or absorbed carrier condition is assumed. -/
import Msverify.K3.Core.ForcedFull
import Msverify.ExternalInputs.ExternalInputs
import Msverify.K3.Q2.JointFractional

namespace Msverify.K3.Direct

open Q2.JointFractional ExternalInputs
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

noncomputable def z (a : A) : ℝ := ForcedFull.mass X a / I.d2

theorem bounds (a : A) :
    0 ≤ z X a ∧ z X a * I.d2 ≤ X.aggregate a ∧
    X.aggregate a ≤ z X a * I.d2 + (I.d1-I.d2) := by
  have hn : 0 ≤ ForcedFull.mass X a := by
    rw [ForcedFull.mass_eq]
    exact add_nonneg (mul_nonneg I.d2_pos.le (add_nonneg (X.normalized_nonneg _ _)
      (X.normalized_nonneg _ _))) (X.nonneg _ _)
  unfold z
  rw [div_mul_cancel₀ _ I.d2_pos.ne']
  refine ⟨div_nonneg hn I.d2_pos.le,ForcedFull.mass_le X a,?_⟩
  unfold ForcedFull.mass
  linarith [mul_le_mul_of_nonneg_left (X.windows.normalized_bounds 0 a).2
    (sub_nonneg.mpr I.d2_le_d1)]

theorem balance (S : Finset V) :
    (∑ v ∈ S, div tail head (z X) v) * I.d2 =
    I.d2 * (∑ v ∈ S, allBalance I.source I.terminal v : ℤ) +
      (I.d3 - I.d2) * ((if I.source ∈ S then 1 else 0) -
        if I.terminal 2 ∈ S then 1 else 0) := by
  have hp : ∑ v ∈ S, div tail head (X.normalized 0) v =
      (if I.source ∈ S then (1:ℝ) else 0) - if I.terminal 0 ∈ S then 1 else 0 := by
    simp_rw [X.div_normalized]
    exact sum_realEndpointBalance _ _ _ _
  rw [crossing_identity] at hp ⊢
  unfold z ForcedFull.mass allBalance
  simp only [← Finset.sum_div,← sub_div,div_mul_cancel₀ _ I.d2_pos.ne',
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,sum_endpointBalance]
  have h := X.aggregate_cut_identity S
  split_ifs at * <;> push_cast <;> linarith [congrArg (fun t => (I.d1-I.d2)*t) hp]

/-- The total is a count, one unit per destination. -/
structure Rounded (N : A → ℤ) : Prop where
  rows : ∀ a, ⌊z X a⌋ ≤ N a ∧ N a ≤ ⌈z X a⌉
  divs : ∀ v, div tail head N v = allBalance I.source I.terminal v

theorem exists_rounded : ∃ N, Rounded X N := by
  have hb : ∑ v, allBalance I.source I.terminal v = 0 := by
    simp [allBalance,Finset.sum_add_distrib,sum_endpointBalance]
  obtain ⟨N,hN,hd⟩ := Caps.near (tail := tail) (head := head) (z X) _ hb (by
    intro S
    rw [← mul_lt_mul_iff_left₀ I.d2_pos,add_mul,balance]
    split_ifs <;> linarith [I.d3_pos,I.d3_le_d2])
  exact ⟨N,hN,hd⟩

variable {X} {N : A → ℤ}

theorem Rounded.nn (h : Rounded X N) (a : A) : 0 ≤ N a :=
  (Int.floor_nonneg.mpr (bounds X a).1).trans (h.rows a).1

theorem Rounded.small (h : Rounded X N) (a : A) (k : ℤ)
    (ha : X.aggregate a ≤ k * I.d2) : N a ≤ k :=
  (h.rows a).2.trans (Int.ceil_le.mpr ((mul_le_mul_iff_left₀ I.d2_pos).mp
    ((bounds X a).2.1.trans ha)))

theorem Rounded.large (h : Rounded X N) (a : A) :
    X.aggregate a < I.d1 + (N a : ℝ) * I.d2 := by
  have hh := (Int.floor_le_iff.mp (h.rows a).1)
  linarith [(bounds X a).2.2,mul_lt_mul_of_pos_right hh I.d2_pos]

theorem Rounded.paths (h : Rounded X N) :
    ∃ p : Routing tail head I.source I.terminal, pathLoad p = N :=
  three_paths I.dag I.terminal_ne_source h.nn h.divs

theorem total_bound (X : K3FractionalFlow tail head I) (a : A) :
    X.aggregate a ≤ I.d1 + I.d2 + I.d3 := by
  rw [X.aggregate_eq_normalized_three]
  exact add_le_add (add_le_add
    (mul_le_of_le_one_right I.d1_pos.le (X.windows.normalized_bounds 0 a).2)
    (mul_le_of_le_one_right I.d2_pos.le (X.windows.normalized_bounds 1 a).2))
    (mul_le_of_le_one_right I.d3_pos.le (X.windows.normalized_bounds 2 a).2)

theorem Rounded.thresholds (h : Rounded X N) (a : A) :
    (X.aggregate a ≤ I.d2 → N a ≤ 1) ∧
    (X.aggregate a ≤ 2*I.d2 → N a ≤ 2) ∧
    (X.aggregate a = 0 → N a = 0) := by
  refine ⟨fun ha => h.small a 1 (by simpa),fun ha => h.small a 2 (by simpa),fun ha => ?_⟩
  exact le_antisymm (h.small a 0 (by simp [ha])) (h.nn a)

def Forbidden (X : K3FractionalFlow tail head I) (N : A → ℤ) (a : A) : Prop :=
  N a = 1 ∧ I.d1 + I.d3 < X.aggregate a

theorem Rounded.band (h : Rounded X N) {a : A} (ha : Forbidden X N a) :
    I.d1 + I.d3 < X.aggregate a ∧ X.aggregate a < I.d1 + I.d2 := by
  have hh := h.large a
  rw [ha.1,Int.cast_one,one_mul] at hh
  exact ⟨ha.2,hh⟩

theorem Rounded.per_arc (h : Rounded X N) (p : Routing tail head I.source I.terminal)
    (hp : pathLoad p = N) (a : A) :
    routingLoad tail head I.demand p a ≤ X.aggregate a + I.d1 ∧
    (X.aggregate a ≤ routingLoad tail head I.demand p a + I.d1 ↔
      (Forbidden X N a → (p 2).flow a = 0)) := by
  have hlo := h.large a
  have hu := h.thresholds a
  have hn := (X.isFractional tail head).1 a
  have hb := total_bound X a
  rw [← hp,pathLoad] at hlo hu
  rw [routingLoad,Fin.sum_univ_three,← hp,Forbidden,pathLoad]
  change I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) + I.d3 * ((p 2).flow a : ℝ) ≤ _ ∧
    (_ ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) + I.d3 * ((p 2).flow a : ℝ) + _ ↔ _)
  have d := I.d2_le_d1
  have f := I.d3_le_d2
  have g := I.d3_pos
  rcases (p 0).flow_eq_zero_or_one a with hq|hq <;>
    rcases (p 1).flow_eq_zero_or_one a with hr|hr <;>
    rcases (p 2).flow_eq_zero_or_one a with ht|ht <;>
    norm_num [hq,hr,ht] at hlo hu ⊢ <;> grind


theorem Rounded.good_iff (h : Rounded X N) (p : Routing tail head I.source I.terminal)
    (hp : pathLoad p = N) :
    FinalGood tail head X p ↔ ∀ a, Forbidden X N a → (p 2).flow a = 0 := by
  unfold FinalGood
  apply forall_congr'
  intro a
  obtain ⟨hu,he⟩ := h.per_arc p hp a
  rw [abs_le,← he]
  constructor
  · rintro ⟨h1,_⟩
    linarith
  · intro h1
    constructor <;> linarith

/-- Delete singleton arcs whose third label would violate the lower inequality. -/
noncomputable def available (X : K3FractionalFlow tail head I) (N : A → ℤ) (a : A) : ℤ := by
  classical
  exact if Forbidden X N a then 0 else N a

theorem Rounded.cut_iff (h : Rounded X N) :
    (∃ p : Routing tail head I.source I.terminal, pathLoad p = N ∧ FinalGood tail head X p) ↔
      STCutCondition tail head I.source (I.terminal 2) 1 (available X N) := by
  classical
  have ht := (I.terminal_ne_source 2).symm
  have hc (a) : 0 ≤ available X N a := by
    unfold available
    split
    · exact le_rfl
    · exact h.nn a
  rw [← integralSTFlow_iff_cut tail head ht (show (0:ℤ) ≤ 1 by decide) hc]
  constructor
  · rintro ⟨p,hp,hg⟩
    have he := (h.good_iff p hp).mp hg
    refine ⟨(p 2).flow,fun a => ⟨(p 2).flow_nonneg a,?_⟩,fun v => ?_⟩
    · unfold available
      split
      · exact (he a ‹_›).le
      · rw [← hp,pathLoad]
        have := (p 0).flow_nonneg a
        have := (p 1).flow_nonneg a
        omega
    · rw [(p 2).div_flow,endpointBalance_eq_stBalance ht]
  · rintro ⟨f,hf,hd⟩
    obtain ⟨P,hP⟩ := exists_directedPath_eq_integerUnitFlow tail head (I.terminal_ne_source 2)
      I.dag f (fun a => (hf a).1) (fun v => by rw [hd,endpointBalance_eq_stBalance ht])
    have ha (a) : P.flow a ≤ available X N a := (hP a) ▸ (hf a).2
    have hb (a) : P.flow a ≤ N a := by
      apply (ha a).trans
      unfold available
      split
      · exact h.nn a
      · exact le_rfl
    obtain ⟨p,hp2,hp⟩ := extend_third I.dag I.terminal_ne_source h.divs P hb
    refine ⟨p,hp,(h.good_iff p hp).mpr ?_⟩
    intro a he
    rw [hp2]
    exact le_antisymm (by simpa [available,he] using ha a) (P.flow_nonneg a)

/-- The third path may be chosen after fixing the rounded count. -/
theorem outside_band (X : K3FractionalFlow tail head I)
    (hs : ∀ a, I.d1 + I.d3 < X.aggregate a → I.d1 + I.d2 ≤ X.aggregate a) :
    ∃ p : Routing tail head I.source I.terminal, FinalGood tail head X p := by
  obtain ⟨N,h⟩ := exists_rounded X
  obtain ⟨p,hp⟩ := h.paths
  exact ⟨p,(h.good_iff p hp).mpr fun a ha => False.elim ((h.band ha).2.not_ge (hs a ha.2))⟩

/-- Stronger than the four upper sharing rules, without the JS carrier requirement. -/
theorem count_caps (X : K3FractionalFlow tail head I) :
    ∃ p : Routing tail head I.source I.terminal, ∀ a,
      (X.aggregate a = 0 → pathLoad p a = 0) ∧
      (X.aggregate a ≤ I.d2 → pathLoad p a ≤ 1) ∧
      (X.aggregate a ≤ 2*I.d2 → pathLoad p a ≤ 2) ∧
      routingLoad tail head I.demand p a ≤ X.aggregate a + I.d1 ∧
      (X.aggregate a ≤ I.d1 + I.d3 ∨ I.d1 + I.d2 ≤ X.aggregate a →
        X.aggregate a ≤ routingLoad tail head I.demand p a + I.d1) := by
  obtain ⟨N,h⟩ := exists_rounded X
  obtain ⟨p,hp⟩ := h.paths
  refine ⟨p,fun a => ?_⟩
  have ht := h.thresholds a
  obtain ⟨hu,hw⟩ := h.per_arc p hp a
  rw [hp]
  refine ⟨ht.2.2,ht.1,ht.2.1,hu,fun hs => hw.mpr fun he => ?_⟩
  have := h.band he
  rcases hs with h1|h2 <;> linarith


end Msverify.K3.Direct
