/-
# SimultaneousCaps.lean — Stage 3 / K36--K37

Full graph-level Hoffman formalizations of:

* V1Q2: ordinary carriers, `m ≥ 2`, `q ≥ 2`, cap 1 on thin arcs and
  cap `q` on mid arcs;
* CAP-M1: absorbed carriers, `m = 1`, cap 1 on thin arcs and cap
  `q+1` on mid arcs.

Arcs of load at least `d₂` retain infinite upper capacity.  Every cut,
source placement, terminal placement, and the zero-exit case is covered.
-/
import Msverify.K3.Core.FinalCap

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- A mid arc has aggregate load in `[d₃,d₂)`. -/
def K3FractionalFlow.Mid
    (X : K3FractionalFlow tail head I) (a : A) : Prop :=
  I.d3 ≤ X.aggregate a ∧ X.aggregate a < I.d2

/-- Optional upper bound with separate thin and mid capacities. -/
noncomputable def simultaneousCapUpper
    (X : K3FractionalFlow tail head I)
    (thinCap midCap : ℤ) (a : A) : ExtendedUpper := by
  classical
  exact if X.Thin a then some thinCap
    else if X.Mid a then some midCap else none

/-- Thin exits of a cut. -/
noncomputable def thinExits
    (X : K3FractionalFlow tail head I) (S : Finset V) : Finset A := by
  classical
  exact (outCut tail head S).filter X.Thin

/-- Mid exits of a cut. -/
noncomputable def midExits
    (X : K3FractionalFlow tail head I) (S : Finset V) : Finset A := by
  classical
  exact (outCut tail head S).filter X.Mid

theorem thin_not_mid
    (X : K3FractionalFlow tail head I) (a : A)
    (hthin : X.Thin a) :
    ¬X.Mid a := by
  intro hmid
  exact (not_lt_of_ge hmid.1) hthin

theorem thinExits_disjoint_midExits
    (X : K3FractionalFlow tail head I) (S : Finset V) :
    Disjoint (thinExits X S) (midExits X S) := by
  classical
  rw [Finset.disjoint_left]
  intro a hthin hmid
  have hthin' : a ∈ outCut tail head S ∧ X.Thin a := by
    simpa [thinExits] using hthin
  have hmid' : a ∈ outCut tail head S ∧ X.Mid a := by
    simpa [midExits] using hmid
  exact thin_not_mid X a
    hthin'.2 hmid'.2

/-- If every exit is thin or mid, the two filtered sets partition the
entire outgoing cut. -/
theorem thinExits_union_midExits
    (X : K3FractionalFlow tail head I) (S : Finset V)
    (hfinite :
      ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a) :
    thinExits X S ∪ midExits X S = outCut tail head S := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with ht | hm
    · have ht' : a ∈ outCut tail head S ∧ X.Thin a := by
        simpa [thinExits] using ht
      exact ht'.1
    · have hm' : a ∈ outCut tail head S ∧ X.Mid a := by
        simpa [midExits] using hm
      exact hm'.1
  · intro ha
    rcases hfinite a ha with ht | hm
    · apply Finset.mem_union_left
      simpa [thinExits] using
        (Finset.mem_filter.mpr ⟨ha, ht⟩)
    · apply Finset.mem_union_right
      simpa [midExits] using
        (Finset.mem_filter.mpr ⟨ha, hm⟩)

/-- Exact finite upper-capacity sum on a thin/mid cut. -/
theorem simultaneousCapUpper_sum
    (X : K3FractionalFlow tail head I)
    (thinCap midCap : ℤ)
    (S : Finset V)
    (hfinite :
      ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a) :
    (∑ a ∈ outCut tail head S,
        (simultaneousCapUpper X thinCap midCap a).getD 0) =
      ((thinExits X S).card : ℤ) * thinCap +
        ((midExits X S).card : ℤ) * midCap := by
  classical
  have hpartition := thinExits_union_midExits X S hfinite
  rw [← hpartition,
    Finset.sum_union (thinExits_disjoint_midExits X S)]
  congr 1
  · calc
      (∑ a ∈ thinExits X S,
          (simultaneousCapUpper X thinCap midCap a).getD 0) =
          ∑ _a ∈ thinExits X S, thinCap := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha' : a ∈ outCut tail head S ∧ X.Thin a := by
              simpa [thinExits] using ha
            have ht := ha'.2
            simp [simultaneousCapUpper, ht]
      _ = ((thinExits X S).card : ℤ) * thinCap := by simp
  · calc
      (∑ a ∈ midExits X S,
          (simultaneousCapUpper X thinCap midCap a).getD 0) =
          ∑ _a ∈ midExits X S, midCap := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha' : a ∈ outCut tail head S ∧ X.Mid a := by
              simpa [midExits] using ha
            have hm := ha'.2
            have ht : ¬X.Thin a := by
              intro hthin
              exact thin_not_mid X a hthin hm
            simp [simultaneousCapUpper, ht, hm]
      _ = ((midExits X S).card : ℤ) * midCap := by simp

/-- Strict fractional mass upper bound for a nonempty finite-cap cut. -/
theorem K3FractionalFlow.finiteCap_outMass_lt
    (X : K3FractionalFlow tail head I)
    (S : Finset V)
    (hout : (outCut tail head S).Nonempty)
    (hfinite :
      ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a) :
    (∑ a ∈ outCut tail head S, X.aggregate a) <
      ((thinExits X S).card : ℝ) * I.d3 +
        ((midExits X S).card : ℝ) * I.d2 := by
  classical
  have hpoint :
      ∀ a ∈ outCut tail head S,
        X.aggregate a ≤ if X.Thin a then I.d3 else I.d2 := by
    intro a ha
    by_cases ht : X.Thin a
    · simp [ht, le_of_lt ht]
    · have hm : X.Mid a := (hfinite a ha).resolve_left ht
      simp [ht, le_of_lt hm.2]
  obtain ⟨w, hw⟩ := hout
  have hstrict :
      X.aggregate w <
        if X.Thin w then I.d3 else I.d2 := by
    by_cases ht : X.Thin w
    · have htLoad : X.aggregate w < I.d3 := by
        exact ht
      simpa only [if_pos ht] using htLoad
    · have hm : X.Mid w := (hfinite w hw).resolve_left ht
      simpa [ht] using hm.2
  have hsum :
      (∑ a ∈ outCut tail head S, X.aggregate a) <
        ∑ a ∈ outCut tail head S,
          if X.Thin a then I.d3 else I.d2 :=
    Finset.sum_lt_sum hpoint ⟨w, hw, hstrict⟩
  have hpartition := thinExits_union_midExits X S hfinite
  calc
    (∑ a ∈ outCut tail head S, X.aggregate a) <
        ∑ a ∈ outCut tail head S,
          if X.Thin a then I.d3 else I.d2 := hsum
    _ = ∑ a ∈ thinExits X S,
          (if X.Thin a then I.d3 else I.d2) +
        ∑ a ∈ midExits X S,
          (if X.Thin a then I.d3 else I.d2) := by
      rw [← Finset.sum_union (thinExits_disjoint_midExits X S),
        hpartition]
    _ = ((thinExits X S).card : ℝ) * I.d3 +
        ((midExits X S).card : ℝ) * I.d2 := by
      congr 1
      · calc
          (∑ a ∈ thinExits X S,
              (if X.Thin a then I.d3 else I.d2)) =
              ∑ _a ∈ thinExits X S, I.d3 := by
                apply Finset.sum_congr rfl
                intro a ha
                have ha' : a ∈ outCut tail head S ∧ X.Thin a := by
                  simpa [thinExits] using ha
                simpa only [if_pos ha'.2]
          _ = ((thinExits X S).card : ℝ) * I.d3 := by simp
      · calc
          (∑ a ∈ midExits X S,
              (if X.Thin a then I.d3 else I.d2)) =
              ∑ _a ∈ midExits X S, I.d2 := by
                apply Finset.sum_congr rfl
                intro a ha
                have ha' : a ∈ outCut tail head S ∧ X.Mid a := by
                  simpa [midExits] using ha
                have ht : ¬X.Thin a :=
                  fun hthin => thin_not_mid X a hthin ha'.2
                simpa only [if_neg ht]
          _ = ((midExits X S).card : ℝ) * I.d2 := by simp

theorem K3Instance.rho2_lt_c
    (I : K3Instance tail head) :
    I.rho2 < I.c := by
  simpa [K3Instance.c] using
    I.rho2_lt_e3.trans_le I.e3_le_e2

theorem K3Instance.d2_eq_c_add_rho2
    (I : K3Instance tail head) :
    I.d2 = I.c + I.rho2 := by
  unfold K3Instance.c K3Instance.rho2
  ring

theorem K3Instance.d2_lt_two_c
    (I : K3Instance tail head) :
    I.d2 < 2 * I.c := by
  rw [I.d2_eq_c_add_rho2]
  linarith [I.rho2_lt_c]

/-- A mid arc's hard lower count is at most one. -/
theorem K3FractionalFlow.undiscountedLower_le_one_of_mid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (a : A) (hmid : X.Mid a) :
    X.undiscountedLower a ≤ 1 := by
  by_cases hzero : X.undiscountedLower a = 0
  · omega
  · have hlower :
        (X.undiscountedLower a : ℝ) <
          X.aggregate a / I.c :=
      (k3_window_certificate X hdec).lower_support a hzero |>.2.2.1
    have hratio : X.aggregate a / I.c < 2 := by
      apply (div_lt_iff₀ I.e2_pos).2
      exact hmid.2.trans I.d2_lt_two_c
    have hcast : (X.undiscountedLower a : ℝ) < 2 :=
      hlower.trans hratio
    have hint : X.undiscountedLower a < 2 := by
      exact_mod_cast hcast
    omega

/-- Compatibility of the hard lower window with arbitrary nonnegative
thin cap and mid cap at least one. -/
theorem simultaneousCap_boundsValid
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (thinCap midCap : ℤ)
    (hthinCap : 0 ≤ thinCap)
    (hmidCap : 1 ≤ midCap) :
    ExtendedBoundsValid X.undiscountedLower
      (simultaneousCapUpper X thinCap midCap) := by
  classical
  intro a
  refine ⟨X.undiscountedLower_nonneg a, ?_⟩
  intro u hu
  by_cases ht : X.Thin a
  · have hzero :=
      (k3_window_certificate X hdec).thin_lower_zero a ht
    simp [simultaneousCapUpper, ht] at hu
    subst u
    rw [hzero]
    exact hthinCap
  · by_cases hm : X.Mid a
    · simp [simultaneousCapUpper, ht, hm] at hu
      subst u
      exact (X.undiscountedLower_le_one_of_mid hdec a hm).trans hmidCap
    · simp [simultaneousCapUpper, ht, hm] at hu

/-- Ordinary-system inside-cut arithmetic for V1Q2. -/
theorem v1q2_inside_arithmetic
    {kt km c d3 rho2 : ℝ}
    (hkt : 0 ≤ kt) (hkm : 0 ≤ km)
    (hc : 0 < c) (hd3c : d3 ≤ c) (hrho : rho2 < c) :
    ¬(kt + 2 * km + 1) * c <
      kt * d3 + km * (c + rho2) := by
  intro hbad
  have hgapT : 0 ≤ kt * (c - d3) :=
    mul_nonneg hkt (sub_nonneg.mpr hd3c)
  have hgapM : 0 ≤ km * (c - rho2) :=
    mul_nonneg hkm (sub_nonneg.mpr (le_of_lt hrho))
  nlinarith

/-- Ordinary-system source-outside arithmetic for V1Q2. -/
theorem v1q2_outside_arithmetic
    {kt km c d3 rho2 : ℝ}
    (hkt : 0 ≤ kt) (hkm : 0 ≤ km)
    (hc : 0 < c) (h2d3c : 2 * d3 ≤ c)
    (hrho : rho2 < d3) :
    ¬(kt + 2 * km + 1) * c <
      kt * d3 + km * (c + rho2) + rho2 + d3 := by
  intro hbad
  have hd3c : d3 ≤ c := by nlinarith
  have hrhoc : rho2 ≤ c := by nlinarith
  have hgapT : 0 ≤ kt * (c - d3) :=
    mul_nonneg hkt (sub_nonneg.mpr hd3c)
  have hgapM : 0 ≤ km * (c - rho2) :=
    mul_nonneg hkm (sub_nonneg.mpr hrhoc)
  have hlast : 0 < c - rho2 - d3 := by nlinarith
  nlinarith

/-- Absorbed-system source-outside arithmetic for CAP-M1. -/
theorem capM1_outside_arithmetic
    {kt km c rho2 : ℝ}
    (hkt : 0 ≤ kt) (hkm : 0 ≤ km)
    (hc : 0 < c) (hrho : rho2 < c) :
    ¬(kt + 2 * km + 1) * c <
      kt * c + km * (c + rho2) + rho2 := by
  intro hbad
  have hgapM : 0 ≤ km * (c - rho2) :=
    mul_nonneg hkm (sub_nonneg.mpr (le_of_lt hrho))
  nlinarith

/-- A simultaneous-cap witness carrier. -/
structure SimultaneousCappedCarrier
    (X : K3FractionalFlow tail head I)
    (supply : V → ℤ)
    (thinCap midCap : ℤ) where
  carrier : A → ℤ
  nonneg : ∀ a, 0 ≤ carrier a
  lower : ∀ a, X.undiscountedLower a ≤ carrier a
  thin_cap : ∀ a, X.Thin a → carrier a ≤ thinCap
  mid_cap : ∀ a, X.Mid a → carrier a ≤ midCap
  divergence : ∀ v, div tail head carrier v = supply v

/-- Complete Hoffman cut condition for V1Q2. -/
theorem v1q2_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (hq : (2 : ℤ) ≤ I.q) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower
      (simultaneousCapUpper X 1 I.q)
      (lowerSupply tail head I) := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, ¬X.Thin a ∧ ¬X.Mid a
  · left
    obtain ⟨a, ha, ht, hm'⟩ := hinfinite
    exact ⟨a, ha, by
      simp [simultaneousCapUpper, ht, hm']⟩
  · right
    have hfinite :
        ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a := by
      intro a ha
      by_cases ht : X.Thin a
      · exact Or.inl ht
      · right
        by_contra hm'
        exact hinfinite ⟨a, ha, ht, hm'⟩
    rw [simultaneousCapUpper_sum X 1 I.q S hfinite]
    simp only [mul_one]
    by_cases hout : (outCut tail head S).Nonempty
    · let kt : ℤ := ((thinExits X S).card : ℤ)
      let km : ℤ := ((midExits X S).card : ℤ)
      let B : ℤ := ∑ v ∈ S, lowerSupply tail head I v
      let L : ℤ :=
        ∑ a ∈ inCut tail head S, X.undiscountedLower a
      have hkt : 0 ≤ kt := by
        dsimp [kt]
        omega
      have hkm : 0 ≤ km := by
        dsimp [km]
        omega
      have hktReal : 0 ≤ (kt : ℝ) := by exact_mod_cast hkt
      have hkmReal : 0 ≤ (km : ℝ) := by exact_mod_cast hkm
      have hc : 0 < I.c := I.e2_pos
      have hmass :=
        X.finiteCap_outMass_lt S hout hfinite
      change
        (∑ a ∈ outCut tail head S, X.aggregate a) <
          (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 at hmass
      by_contra hcut
      have hviol :
          kt + km * I.q + 1 ≤ B + L := by
        dsimp [kt, km, B, L] at *
        omega
      have hviolReal :
          (kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1 ≤
            (B : ℝ) + (L : ℝ) := by
        exact_mod_cast hviol
      have hviolScaled :
          ((kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1) * I.c ≤
            ((B : ℝ) + (L : ℝ)) * I.c :=
        mul_le_mul_of_nonneg_right hviolReal hc.le
      have hqReal : (2 : ℝ) ≤ (I.q : ℝ) := by
        exact_mod_cast hq
      have htwoKm :
          2 * (km : ℝ) ≤ (km : ℝ) * (I.q : ℝ) := by
        nlinarith [
          mul_nonneg hkmReal
            (sub_nonneg.mpr hqReal)]
      have hcapLower :
          ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c ≤
            ((kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1) * I.c :=
        mul_le_mul_of_nonneg_right (by linarith) hc.le
      have hInNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.aggregate a :=
        Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
      have hP1InNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.normalized 0 a :=
        Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
      by_cases hs : I.source ∈ S
      · have hcarrier :=
          X.c_mul_lowerSupply_le_cut_of_source_mem S hs
        change
          I.c * (B : ℝ) ≤
            (∑ a ∈ outCut tail head S, X.aggregate a) -
              ∑ a ∈ inCut tail head S, X.aggregate a at hcarrier
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hrhoP1 :
              0 ≤ I.rho1 *
                ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_nonneg I.rho1_nonneg hP1InNonneg
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1) * I.c <
                ∑ a ∈ outCut tail head S, X.aggregate a := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 :=
            hcapLower.trans_lt (hcapOut.trans hmass)
          rw [I.d2_eq_c_add_rho2] at hbad
          exact v1q2_inside_arithmetic
            hktReal hkmReal hc
            (by simpa [K3Instance.c, K3Instance.e3] using I.e3_le_e2)
            I.rho2_lt_c hbad
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          rw [hLzero] at hviolScaled
          norm_num at hviolScaled
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1) * I.c ≤
                ∑ a ∈ outCut tail head S, X.aggregate a := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 :=
            (hcapLower.trans hcapOut).trans_lt hmass
          rw [I.d2_eq_c_add_rho2] at hbad
          exact v1q2_inside_arithmetic
            hktReal hkmReal hc
            (by simpa [K3Instance.c, K3Instance.e3] using I.e3_le_e2)
            I.rho2_lt_c hbad
      · have hs' : I.source ∉ S := hs
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hcross :=
            X.inCut_aggregate_eq_lower_source_out S hs'
          change
            (∑ a ∈ inCut tail head S, X.aggregate a) =
              (∑ a ∈ outCut tail head S, X.aggregate a) -
                I.c * (B : ℝ) +
                I.rho1 *
                  (if I.terminal 0 ∈ S then 1 else 0) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) +
                I.d3 *
                  (if I.terminal 2 ∈ S then 1 else 0) at hcross
          have hp1 :=
            X.normalizedFirst_inCut_ge_indicator S hs'
          have hrhoCancel :
              I.rho1 *
                  (if I.terminal 0 ∈ S then (1 : ℝ) else 0) ≤
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_le_mul_of_nonneg_left hp1 I.rho1_nonneg
          have hi1 :
              0 ≤ (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hi2 :
              0 ≤ (if I.terminal 2 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 2 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hresidual :
              I.rho2 *
                    (if I.terminal 1 ∈ S then (1 : ℝ) else 0) +
                  I.d3 *
                    (if I.terminal 2 ∈ S then (1 : ℝ) else 0) ≤
                I.rho2 + I.d3 := by
            nlinarith [
              mul_le_mul_of_nonneg_left hi1.2 I.rho2_nonneg,
              mul_le_mul_of_nonneg_left hi2.2 I.d3_pos.le]
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * (I.q : ℝ) + 1) * I.c <
                (∑ a ∈ outCut tail head S, X.aggregate a) +
                  I.rho2 *
                    (if I.terminal 1 ∈ S then (1 : ℝ) else 0) +
                  I.d3 *
                    (if I.terminal 2 ∈ S then (1 : ℝ) else 0) := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 +
                  I.rho2 + I.d3 := by
            nlinarith
          rw [I.d2_eq_c_add_rho2] at hbad
          exact v1q2_outside_arithmetic
            hktReal hkmReal hc
            (two_e3_le_c_of_two_le_m (I := I) hm)
            I.rho2_lt_e3 hbad
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          have hBnonpos : B ≤ 0 := by
            dsimp [B]
            exact lowerSupply_sum_nonpos_of_source_not_mem S hs'
          have hqNonneg : 0 ≤ I.q := by omega
          have hcapNonneg : 0 ≤ kt + km * I.q :=
            add_nonneg hkt (mul_nonneg hkm hqNonneg)
          omega
    · have houtEmpty :
          outCut tail head S = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hout
      have hclosed : SuccessorClosed tail head S := houtEmpty
      have hbase :=
        undiscountedLower_successorClosed_cut X hdec hm S hclosed
      simpa [houtEmpty, thinExits, midExits] using hbase

/-- **K36 / V1Q2.**  The ordinary simultaneous thin/mid cap system is
feasible when `m ≥ 2` and `q ≥ 2`. -/
theorem v1q2
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : (2 : ℤ) ≤ I.m)
    (hq : (2 : ℤ) ≤ I.q) :
    Nonempty
      (SimultaneousCappedCarrier X
        (lowerSupply tail head I) 1 I.q) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (simultaneousCap_boundsValid X hdec 1 I.q
        (by norm_num) (I.one_le_q))
      (lowerSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (v1q2_cut X hdec hm hq)
  refine ⟨{
    carrier := n
    nonneg := ?_
    lower := fun a => (hn.1 a).1
    thin_cap := ?_
    mid_cap := ?_
    divergence := hn.2 }⟩
  · intro a
    exact (X.undiscountedLower_nonneg a).trans (hn.1 a).1
  · intro a ht
    exact (hn.1 a).2 1
      (by simp [simultaneousCapUpper, ht])
  · intro a hm'
    have ht : ¬X.Thin a :=
      fun hthin => thin_not_mid X a hthin hm'
    exact (hn.1 a).2 I.q
      (by simp [simultaneousCapUpper, ht, hm'])

/-- Complete Hoffman cut condition for CAP-M1. -/
theorem capM1_cut
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    ExtendedHoffmanCutCondition tail head
      X.undiscountedLower
      (simultaneousCapUpper X 1 (I.q + 1))
      (absorbedSupply tail head I) := by
  classical
  intro S
  by_cases hinfinite :
      ∃ a ∈ outCut tail head S, ¬X.Thin a ∧ ¬X.Mid a
  · left
    obtain ⟨a, ha, ht, hm'⟩ := hinfinite
    exact ⟨a, ha, by
      simp [simultaneousCapUpper, ht, hm']⟩
  · right
    have hfinite :
        ∀ a ∈ outCut tail head S, X.Thin a ∨ X.Mid a := by
      intro a ha
      by_cases ht : X.Thin a
      · exact Or.inl ht
      · right
        by_contra hm'
        exact hinfinite ⟨a, ha, ht, hm'⟩
    rw [simultaneousCapUpper_sum X 1 (I.q + 1) S hfinite]
    simp only [mul_one]
    by_cases hout : (outCut tail head S).Nonempty
    · let kt : ℤ := ((thinExits X S).card : ℤ)
      let km : ℤ := ((midExits X S).card : ℤ)
      let B : ℤ := ∑ v ∈ S, absorbedSupply tail head I v
      let L : ℤ :=
        ∑ a ∈ inCut tail head S, X.undiscountedLower a
      have hkt : 0 ≤ kt := by
        dsimp [kt]
        omega
      have hkm : 0 ≤ km := by
        dsimp [km]
        omega
      have hktReal : 0 ≤ (kt : ℝ) := by exact_mod_cast hkt
      have hkmReal : 0 ≤ (km : ℝ) := by exact_mod_cast hkm
      have hc : 0 < I.c := I.e2_pos
      have hcEq : I.c = I.d3 := by
        unfold K3Instance.c K3Instance.e2 K3Instance.d3
        rw [hm]
        norm_num
      have hmass :=
        X.finiteCap_outMass_lt S hout hfinite
      change
        (∑ a ∈ outCut tail head S, X.aggregate a) <
          (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 at hmass
      by_contra hcut
      have hviol :
          kt + km * (I.q + 1) + 1 ≤ B + L := by
        dsimp [kt, km, B, L] at *
        omega
      have hviolReal :
          (kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1 ≤
            (B : ℝ) + (L : ℝ) := by
        exact_mod_cast hviol
      have hviolScaled :
          ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1) *
              I.c ≤
            ((B : ℝ) + (L : ℝ)) * I.c :=
        mul_le_mul_of_nonneg_right hviolReal hc.le
      have hqReal : (1 : ℝ) ≤ (I.q : ℝ) := by
        exact_mod_cast I.one_le_q
      have htwoKm :
          2 * (km : ℝ) ≤ (km : ℝ) * ((I.q : ℝ) + 1) := by
        nlinarith [
          mul_nonneg hkmReal
            (sub_nonneg.mpr hqReal)]
      have hcapLower :
          ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c ≤
            ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1) *
              I.c :=
        mul_le_mul_of_nonneg_right (by linarith) hc.le
      have hInNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.aggregate a :=
        Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
      have hP1InNonneg :
          0 ≤ ∑ a ∈ inCut tail head S, X.normalized 0 a :=
        Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
      by_cases hs : I.source ∈ S
      · have hcarrier :=
          X.c_mul_absorbedSupply_le_cut_of_source_mem hm S hs
        change
          I.c * (B : ℝ) ≤
            (∑ a ∈ outCut tail head S, X.aggregate a) -
              ∑ a ∈ inCut tail head S, X.aggregate a at hcarrier
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hrhoP1 :
              0 ≤ I.rho1 *
                ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_nonneg I.rho1_nonneg hP1InNonneg
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1) *
                  I.c <
                ∑ a ∈ outCut tail head S, X.aggregate a := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.c +
                  (km : ℝ) * (I.c + I.rho2) := by
            have hraw :=
              hcapLower.trans_lt (hcapOut.trans hmass)
            rw [← hcEq, I.d2_eq_c_add_rho2] at hraw
            exact hraw
          exact v1q2_inside_arithmetic
            hktReal hkmReal hc (le_rfl) I.rho2_lt_c hbad
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          rw [hLzero] at hviolScaled
          norm_num at hviolScaled
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1) *
                  I.c ≤
                ∑ a ∈ outCut tail head S, X.aggregate a := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.c +
                  (km : ℝ) * (I.c + I.rho2) := by
            have hraw :=
              (hcapLower.trans hcapOut).trans_lt hmass
            rw [← hcEq, I.d2_eq_c_add_rho2] at hraw
            exact hraw
          exact v1q2_inside_arithmetic
            hktReal hkmReal hc (le_rfl) I.rho2_lt_c hbad
      · have hs' : I.source ∉ S := hs
        by_cases hsupport :
            ∃ a ∈ inCut tail head S,
              X.undiscountedLower a ≠ 0
        · have hlower :=
            X.c_mul_sum_undiscountedLower_lt_sharp
              hdec (inCut tail head S) hsupport
          change
            I.c * (L : ℝ) <
              (∑ a ∈ inCut tail head S, X.aggregate a) -
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a at hlower
          have hcross :=
            X.inCut_aggregate_eq_absorbed_source_out hm S hs'
          change
            (∑ a ∈ inCut tail head S, X.aggregate a) =
              (∑ a ∈ outCut tail head S, X.aggregate a) -
                I.c * (B : ℝ) +
                I.rho1 *
                  (if I.terminal 0 ∈ S then 1 else 0) +
                I.rho2 *
                  (if I.terminal 1 ∈ S then 1 else 0) at hcross
          have hp1 :=
            X.normalizedFirst_inCut_ge_indicator S hs'
          have hrhoCancel :
              I.rho1 *
                  (if I.terminal 0 ∈ S then (1 : ℝ) else 0) ≤
                I.rho1 *
                  ∑ a ∈ inCut tail head S, X.normalized 0 a :=
            mul_le_mul_of_nonneg_left hp1 I.rho1_nonneg
          have hi1 :
              0 ≤ (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ∧
              (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          have hresidual :
              I.rho2 *
                  (if I.terminal 1 ∈ S then (1 : ℝ) else 0) ≤
                I.rho2 := by
            exact mul_le_of_le_one_right I.rho2_nonneg hi1.2
          have hcapOut :
              ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) + 1) *
                  I.c <
                (∑ a ∈ outCut tail head S, X.aggregate a) +
                  I.rho2 *
                    (if I.terminal 1 ∈ S then (1 : ℝ) else 0) := by
            nlinarith
          have hbad :
              ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                (kt : ℝ) * I.c +
                  (km : ℝ) * (I.c + I.rho2) + I.rho2 := by
            have hraw :
                ((kt : ℝ) + 2 * (km : ℝ) + 1) * I.c <
                  (kt : ℝ) * I.d3 +
                    (km : ℝ) * I.d2 + I.rho2 := by
              nlinarith
            rw [← hcEq, I.d2_eq_c_add_rho2] at hraw
            exact hraw
          exact capM1_outside_arithmetic
            hktReal hkmReal hc I.rho2_lt_c hbad
        · push Not at hsupport
          have hLzero : L = 0 := by
            dsimp [L]
            apply Finset.sum_eq_zero
            intro a ha
            exact hsupport a ha
          have hBnonpos : B ≤ 0 := by
            dsimp [B]
            exact absorbedSupply_sum_nonpos_of_source_not_mem S hs'
          have hqNonneg : 0 ≤ I.q := by
            have := I.one_le_q
            omega
          have hcapNonneg : 0 ≤ kt + km * (I.q + 1) :=
            add_nonneg hkt
              (mul_nonneg hkm (by
                have := I.one_le_q
                omega))
          omega
    · have houtEmpty :
          outCut tail head S = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hout
      have hclosed : SuccessorClosed tail head S := houtEmpty
      have hbase :=
        absorbedLower_successorClosed_cut X hdec hm S hclosed
      simpa [houtEmpty, thinExits, midExits] using hbase

/-- **K37 / CAP-M1.**  The absorbed simultaneous thin/mid cap system is
feasible when `m = 1`. -/
theorem capM1
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) :
    Nonempty
      (SimultaneousCappedCarrier X
        (absorbedSupply tail head I) 1 (I.q + 1)) := by
  classical
  obtain ⟨n, hn⟩ :=
    extendedBoundedTransshipment_of_cut tail head
      (simultaneousCap_boundsValid X hdec 1 (I.q + 1)
        (by norm_num) (by
          have := I.one_le_q
          omega))
      (absorbedSupply_sum_zero
        (tail := tail) (head := head) (I := I))
      (capM1_cut X hdec hm)
  refine ⟨{
    carrier := n
    nonneg := ?_
    lower := fun a => (hn.1 a).1
    thin_cap := ?_
    mid_cap := ?_
    divergence := hn.2 }⟩
  · intro a
    exact (X.undiscountedLower_nonneg a).trans (hn.1 a).1
  · intro a ht
    exact (hn.1 a).2 1
      (by simp [simultaneousCapUpper, ht])
  · intro a hm'
    have ht : ¬X.Thin a :=
      fun hthin => thin_not_mid X a hthin hm'
    exact (hn.1 a).2 (I.q + 1)
      (by simp [simultaneousCapUpper, ht, hm'])

end Msverify
