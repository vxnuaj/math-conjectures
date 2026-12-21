/- Q2-11b. Select the first two paths after subtracting a third unit. -/
import Msverify.K3.Live.JointSelection
import Msverify.K3.Core.UniversalExtraction
import Msverify.K3.Core.TwoPathSelection

namespace Msverify.K3.Live

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

/-- Only guard against a triple on arcs actually visited by P. -/
def NeedsGuard (P : DirectedPath tail head I.source (I.terminal 2)) (a : A) : Prop :=
  X.aggregate a < I.d2 ∨ P.flow a = 1 ∧ X.aggregate a < I.d2 + I.d3

theorem finish (n : A → ℤ)
    (hn : ∀ a, 0 ≤ n a) (hd : ∀ v, div tail head n v = lowerSupply tail head I v)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hl : ∀ a, X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ))
    (ht : ∀ a, X.Thin a → n a + P.flow a ≤ 1)
    (hg : ∀ a, NeedsGuard X P a → n a ≤ I.q) :
    ∃ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1)),
      ∀ a, JS.Rows X n Q R P a := by
  classical
  let G := Finset.univ.filter (NeedsGuard X P)
  obtain ⟨Q,R,ho,hh⟩ := twoPathSelection n hn hd G fun a ha => hg a (Finset.mem_filter.mp ha).2
  have hg' (a) (ha : NeedsGuard X P a) : Q.flow a + R.flow a ≤ 1 := by
    have := hh a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    have := Q.flow_le_one a
    have := R.flow_le_one a
    omega
  refine ⟨Q,R,fun a => ⟨hl a,ho a,fun h => hg' a (Or.inl h),?_,?_,?_⟩⟩
  · intro ha
    have := ht a ha
    have := R.flow_nonneg a
    specialize ho a
    omega
  · intro ha
    have := ht a (show X.aggregate a < I.d3 by linarith [I.d2_le_d1])
    have := Q.flow_nonneg a
    specialize ho a
    omega
  · intro ha
    rcases P.flow_eq_zero_or_one a with h|h
    · have := Q.flow_le_one a
      have := R.flow_le_one a
      omega
    · have := hg' a (Or.inr ⟨h,ha⟩)
      omega

/-- This ceiling bound does not require m=1. -/
theorem band_ceiling (a : A) (ha : X.aggregate a < I.d2 + I.d3) :
    ⌈Caps.z X a⌉ ≤ 3 := by
  have hc : 0 < I.c := I.e2_pos
  have he : I.d3 ≤ I.c := I.e3_le_e2
  apply Int.ceil_le.mpr
  push_cast
  apply (div_le_iff₀ hc).mpr
  linarith [I.d2_lt_two_c,mul_nonneg I.rho1_nonneg (X.normalized_nonneg 0 a)]

/-- Every positive third unit in any carrier with these three cap classes works. -/
theorem any_third (hm : I.m = 1) (hq : 2 ≤ I.q)
    (C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2)
    (hc : ∀ a, X.aggregate a < I.d2 + I.d3 → C.carrier a ≤ 3)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (hp : ∀ a ∈ P.arcs, 0 < C.carrier a) :
    let n := subtractPath tail head C.carrier P
    (∀ a, 0 ≤ n a) ∧ (∀ v, div tail head n v = lowerSupply tail head I v) ∧
    ∃ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1)), ∀ a, JS.Rows X n Q R P a := by
  obtain ⟨_,W,he,hP⟩ := Caps.given_third X hm _ C.lower C.divergence P hp
  have hr : W.residual = subtractPath tail head C.carrier P := by rw [W.residual_eq,he,hP]
  rw [← hr]
  refine ⟨W.residual_nonneg,W.residual_div,finish X W.residual W.residual_nonneg W.residual_div P
    (hP ▸ W.hard_lower) ?_ ?_⟩
  · intro a ha
    rw [hr,subtractPath,sub_add_cancel]
    exact C.thin_cap a ha
  · intro a ha
    rw [hr,subtractPath]
    rcases ha with h|⟨h,h'⟩
    · have hu : C.carrier a ≤ 2 := by
        by_cases ht : X.Thin a
        · exact (C.thin_cap a ht).trans (by decide)
        exact C.mid_cap a ⟨le_of_not_gt ht,h⟩
      have := P.flow_nonneg a
      omega
    · have := hc a h'
      omega

theorem absorbed_joint (hm : I.m = 1) (hq : 2 ≤ I.q) : JS.At X := by
  obtain ⟨C,hC,W,hW⟩ := Caps.extract X hm
  have hp : ∀ a ∈ W.thirdPath.arcs, 0 < C.carrier a := by
    rw [← hW]
    exact W.thirdPath_positive
  obtain ⟨hn,hd,Q,R,h⟩ := any_third X hm hq C
    (fun a ha => (hC a).2.trans (band_ceiling X a ha)) W.thirdPath hp
  exact ⟨_,hn,hd,Q,R,W.thirdPath,h⟩

theorem absorbed_good (hm : I.m = 1) (hq : 2 ≤ I.q) :
    ∃ r : Routing tail head I.source I.terminal, FinalGood tail head X r :=
  JS.finalGood (absorbed_joint X hm hq)

theorem q2_11b : JS.Branch (fun m q => m = 1 ∧ 2 ≤ q) :=
  fun _ _ _ _ _ _ _ _ _ Y _ h => absorbed_joint Y h.1 h.2

theorem remaining_iff : JS.Conjecture ↔
    JS.Branch (fun m q => m = 1 ∧ q = 1) ∧
    JS.Branch (fun m q => 2 ≤ m ∧ q = 1) ∧
    JS.Branch (fun m q => 2 ≤ m ∧ 2 ≤ q) := by
  rw [JS.cases_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,q2_11b,h.2⟩⟩

open C1 in
/-- Apply the branch directly to equation (1), undoing an arbitrary sorting permutation. -/
theorem equationOne_absorbed {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ))
    (h2 : d (σ 1) < 2 * d (σ 2)) (h1 : 2 * d (σ 2) ≤ d (σ 0)) :
    Good tail head s t d x := by
  have hf := (equationOne_iff ht hne).mp hx
  let K : K3Instance tail head :=
    ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic tail head).mpr hac,fun i => hne (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun v => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp flow
  have hm : K.m = 1 := by
    have hm2 : K.m < 2 := Int.floor_lt.mpr (by
      push_cast
      exact (div_lt_iff₀ K.d3_pos).mpr h2)
    have := K.one_le_m
    omega
  have hq : 2 ≤ K.q := Int.le_floor.mpr (by
    push_cast
    apply (le_div_iff₀ K.e2_pos).mpr
    rw [K3Instance.e2,hm,Int.cast_one,one_mul]
    exact h1)
  obtain ⟨r,hr⟩ := absorbed_good Y hm hq
  obtain ⟨p,hp⟩ := unpermute (d := d) σ r
  refine ⟨p,fun a => ?_⟩
  rw [hp,sorted_maximum hs,← hY]
  have hb : |routingLoad tail head (d ∘ σ) r a - Y.aggregate a| ≤ (d ∘ σ) 0 := hr a
  have := abs_le.mp hb
  constructor <;> linarith


end Msverify.K3.Live
