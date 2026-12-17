/-
# PC1Preliminary.lean — Stage 3 / K40

This file formalizes exactly the three preliminary Hoffman-witness classes
for PC1.  The designated mid arc receives cap one; every other thin/mid
arc retains the CAP-M1 cap.  A `PC1CutWitness` records an actual finite
strict Hoffman violation and the required designated exit.

For `m = q = 1` in the open regime, a witness:

* cannot contain the source;
* cannot contain the entire third-terminal-unreachable region; and
* cannot be contained in that region.

The fourth, crossing class is deliberately absent.  Its paper-level
ordered-model proof is Q1/PC1(d), not K40.
-/
import Msverify.K3.Core.SimultaneousCaps

namespace Msverify

open K3Instance K3FractionalFlow

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}
variable {I : K3Instance tail head}

/-- CAP-M1's optional upper bound with one designated mid arc reduced to
capacity one. -/
noncomputable def pc1Upper
    (X : K3FractionalFlow tail head I) (capArc : A) (a : A) :
    ExtendedUpper :=
  if a = capArc then some 1
  else simultaneousCapUpper X 1 (I.q + 1) a

/-- A literal finite strict Hoffman obstruction to PC1.  The designated
arc is stored as an exit because K40 classifies precisely those witnesses;
the extraction of that fact from CAP-M1 is a separate one-line comparison
in the PC1 reduction. -/
structure PC1CutWitness
    (X : K3FractionalFlow tail head I) (capArc : A) where
  set : Finset V
  finite :
    ∀ a ∈ outCut tail head set, pc1Upper X capArc a ≠ none
  designated_exit : capArc ∈ outCut tail head set
  violation :
    (∑ a ∈ outCut tail head set,
        (pc1Upper X capArc a).getD 0) + 1 ≤
      (∑ v ∈ set, absorbedSupply tail head I v) +
        ∑ a ∈ inCut tail head set, X.undiscountedLower a

/-- Finiteness of a PC1 witness means that every outgoing arc is thin or
mid. -/
theorem PC1CutWitness.exit_thin_or_mid
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc)
    (a : A) (ha : a ∈ outCut tail head W.set) :
    X.Thin a ∨ X.Mid a := by
  by_cases hac : a = capArc
  · subst a
    exact Or.inr hcapMid
  · have hfinite := W.finite a ha
    unfold pc1Upper at hfinite
    simp only [if_neg hac] at hfinite
    unfold simultaneousCapUpper at hfinite
    by_cases ht : X.Thin a
    · exact Or.inl ht
    · by_cases hm : X.Mid a
      · exact Or.inr hm
      · simp [ht, hm] at hfinite

/-- On a finite witness cut the PC1 upper sum is the CAP-M1 thin/mid
sum minus `q`, because the designated mid cap changes from `q+1` to `1`.
-/
theorem PC1CutWitness.upper_sum
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc) :
    (∑ a ∈ outCut tail head W.set,
        (pc1Upper X capArc a).getD 0) =
      ((thinExits X W.set).card : ℤ) +
        ((midExits X W.set).card : ℤ) * (I.q + 1) - I.q := by
  classical
  have hfinite :
      ∀ a ∈ outCut tail head W.set, X.Thin a ∨ X.Mid a :=
    W.exit_thin_or_mid X capArc hcapMid
  have hpoint :
      ∀ a ∈ outCut tail head W.set,
        (pc1Upper X capArc a).getD 0 =
          (simultaneousCapUpper X 1 (I.q + 1) a).getD 0 -
            if a = capArc then I.q else 0 := by
    intro a ha
    by_cases hac : a = capArc
    · subst a
      have hnotThin : ¬X.Thin capArc :=
        fun ht => thin_not_mid X capArc ht hcapMid
      simp [pc1Upper, simultaneousCapUpper, hcapMid, hnotThin]
    · simp [pc1Upper, hac]
  calc
    (∑ a ∈ outCut tail head W.set,
        (pc1Upper X capArc a).getD 0) =
        ∑ a ∈ outCut tail head W.set,
          ((simultaneousCapUpper X 1 (I.q + 1) a).getD 0 -
            if a = capArc then I.q else 0) := by
          apply Finset.sum_congr rfl
          exact hpoint
    _ =
        (∑ a ∈ outCut tail head W.set,
          (simultaneousCapUpper X 1 (I.q + 1) a).getD 0) -
        ∑ a ∈ outCut tail head W.set,
          if a = capArc then I.q else 0 := by
          simp_rw [Finset.sum_sub_distrib]
    _ =
        (∑ a ∈ outCut tail head W.set,
          (simultaneousCapUpper X 1 (I.q + 1) a).getD 0) -
        I.q := by
          rw [Finset.sum_ite_eq']
          simp [W.designated_exit]
    _ =
        ((thinExits X W.set).card : ℤ) +
          ((midExits X W.set).card : ℤ) * (I.q + 1) - I.q := by
          rw [simultaneousCapUpper_sum X 1 (I.q + 1)
            W.set hfinite]
          ring

theorem PC1CutWitness.one_le_mid_count
    (X : K3FractionalFlow tail head I)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc) :
    (1 : ℤ) ≤ ((midExits X W.set).card : ℤ) := by
  have hmem : capArc ∈ midExits X W.set := by
    simp [midExits, W.designated_exit, hcapMid]
  have hpos : 0 < (midExits X W.set).card :=
    Finset.card_pos.mpr ⟨capArc, hmem⟩
  omega

/-- When `m=1`, the carrier unit is the third demand. -/
theorem K3Instance.c_eq_d3_of_m_eq_one
    (I : K3Instance tail head) (hm : I.m = 1) :
    I.c = I.d3 := by
  unfold K3Instance.c K3Instance.e2
  rw [hm]
  norm_num

/-- In the `m=q=1` regime, demand order gives `ρ₂≤ρ₁`. -/
theorem K3Instance.rho2_le_rho1_of_m_q_eq_one
    (I : K3Instance tail head)
    (_hm : I.m = 1) (hq : I.q = 1) :
    I.rho2 ≤ I.rho1 := by
  unfold K3Instance.rho1 K3Instance.rho2 K3Instance.e1
  rw [hq]
  norm_num
  exact I.d2_le_d1

/-- On an arc carrying no third commodity, the hard lower count is at
most two when `m=q=1`. -/
theorem K3FractionalFlow.zfree_undiscountedLower_le_two
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (_hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hz : X.commodity 2 a = 0) :
    X.undiscountedLower a ≤ 2 := by
  by_cases hzero : X.undiscountedLower a = 0
  · omega
  · have ht := X.undiscountedLower_lt hdec a hzero
    have hp1 := X.normalized_le_one hdec 0 a
    have hp2 := X.normalized_le_one hdec 1 a
    have hp1nonneg := X.normalized_nonneg 0 a
    have hp2nonneg := X.normalized_nonneg 1 a
    have hc : 0 < I.c := I.e2_pos
    have hrounded :
        X.roundedAggregate a ≤ 2 * I.c := by
      rw [X.roundedAggregate_eq_rounded]
      unfold FoundationWindow.rounded
      rw [hq]
      norm_num
      rw [hz]
      nlinarith [
        mul_le_mul_of_nonneg_left hp1 hc.le,
        mul_le_mul_of_nonneg_left hp2 hc.le]
    have hlower :
        X.lowerWindow a ≤ I.rho2 :=
      (k3_window_certificate X hdec).lower_bounds a |>.2.2
    have hnum :
        X.roundedAggregate a + X.lowerWindow a < 3 * I.c := by
      nlinarith [I.rho2_lt_c]
    have hratio :
        (X.roundedAggregate a + X.lowerWindow a) / I.c < 3 := by
      exact (div_lt_iff₀ hc).2 (by nlinarith)
    have ht3 : (X.undiscountedLower a : ℝ) < 3 :=
      ht.trans hratio
    have ht3Int : X.undiscountedLower a < 3 := by
      exact_mod_cast ht3
    omega

/-- Z-free entry cost used in K40(c).  Every positive hard lower unit
costs `c+ρ₂/2` in aggregate, after averaging the one- and two-unit
possibilities. -/
theorem K3FractionalFlow.zfree_entry_cost
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (a : A) (hz : X.commodity 2 a = 0)
    (hpositive : 0 < X.undiscountedLower a) :
    I.c * (X.undiscountedLower a : ℝ) +
        (I.rho2 / 2) * (X.undiscountedLower a : ℝ) <
      X.aggregate a := by
  let t : ℤ := X.undiscountedLower a
  let p1 : ℝ := X.normalized 0 a
  let p2 : ℝ := X.normalized 1 a
  have htpos : 0 < t := hpositive
  have htTwo : t ≤ 2 :=
    X.zfree_undiscountedLower_le_two hdec hm hq a hz
  have htRealPos : (0 : ℝ) < (t : ℝ) := by
    exact_mod_cast htpos
  have htRealTwo : (t : ℝ) ≤ 2 := by
    exact_mod_cast htTwo
  have hp1nonneg : 0 ≤ p1 := X.normalized_nonneg 0 a
  have hp2nonneg : 0 ≤ p2 := X.normalized_nonneg 1 a
  have hp1one : p1 ≤ 1 := X.normalized_le_one hdec 0 a
  have hp2one : p2 ≤ 1 := X.normalized_le_one hdec 1 a
  have hc : 0 < I.c := I.e2_pos
  have hrhoOrder : I.rho2 ≤ I.rho1 :=
    I.rho2_le_rho1_of_m_q_eq_one hm hq
  have hrounded :
      X.roundedAggregate a = I.c * p1 + I.c * p2 := by
    rw [X.roundedAggregate_eq_rounded]
    unfold FoundationWindow.rounded
    rw [hq]
    norm_num
    rw [hz]
    simp [p1, p2]
  have haggregate :
      X.aggregate a =
        (I.c + I.rho1) * p1 + (I.c + I.rho2) * p2 := by
    rw [X.aggregate_eq_total]
    unfold FoundationWindow.total
    rw [hq]
    norm_num
    rw [hz]
    simp [p1, p2]
  have htRatio :=
    X.undiscountedLower_lt hdec a (ne_of_gt htpos)
  change
    (t : ℝ) <
      (X.roundedAggregate a + X.lowerWindow a) / I.c at htRatio
  have htScaled :
      I.c * (t : ℝ) <
        X.roundedAggregate a + X.lowerWindow a := by
    have := (lt_div_iff₀ hc).mp htRatio
    nlinarith
  by_cases hbranch :
      I.rho2 * p2 - I.rho1 * (1 - p1) ≤ 0
  · have hlowerZero : X.lowerWindow a = 0 := by
      rw [X.lowerWindow_eq_lower]
      unfold FoundationWindow.lower
      rw [max_eq_right hbranch]
    have htSum : (t : ℝ) < p1 + p2 := by
      rw [hlowerZero, hrounded] at htScaled
      nlinarith
    have htLtTwo : (t : ℝ) < 2 := by
      nlinarith
    have htIntLtTwo : t < 2 := by
      exact_mod_cast htLtTwo
    have htEq : t = 1 := by omega
    have hresidual :
        I.rho2 * (p1 + p2) ≤
          I.rho1 * p1 + I.rho2 * p2 := by
      have hgap :
          0 ≤ (I.rho1 - I.rho2) * p1 :=
        mul_nonneg (sub_nonneg.mpr hrhoOrder) hp1nonneg
      nlinarith
    rw [haggregate]
    change
      I.c * (t : ℝ) + I.rho2 / 2 * (t : ℝ) <
        (I.c + I.rho1) * p1 + (I.c + I.rho2) * p2
    rw [htEq]
    norm_num at htScaled ⊢
    have hsumOne : (1 : ℝ) < p1 + p2 := by
      have h := htSum
      rw [htEq] at h
      norm_num at h
      exact h
    have hroundedStrict :
        I.c < I.c * (p1 + p2) :=
      by
        have h := mul_lt_mul_of_pos_left hsumOne hc
        nlinarith
    by_cases hrhoZero : I.rho2 = 0
    · rw [hrhoZero] at hresidual ⊢
      norm_num at hresidual ⊢
      nlinarith
    · have hrhoPos : 0 < I.rho2 :=
        lt_of_le_of_ne I.rho2_nonneg (Ne.symm hrhoZero)
      have hresidualStrict :
          I.rho2 <
            I.rho1 * p1 + I.rho2 * p2 := by
        have h :=
          (mul_lt_mul_of_pos_left hsumOne hrhoPos).trans_le hresidual
        nlinarith
      nlinarith
  · have hbranchPos :
        0 < I.rho2 * p2 - I.rho1 * (1 - p1) := by
      exact lt_of_not_ge hbranch
    have hlowerFormula :
        X.lowerWindow a =
          I.rho2 * p2 - I.rho1 * (1 - p1) := by
      rw [X.lowerWindow_eq_lower]
      unfold FoundationWindow.lower
      rw [max_eq_left hbranchPos.le]
    have hresidualFloor :
        (I.rho2 / 2) * (t : ℝ) ≤ I.rho1 := by
      have hmul :
          I.rho2 * (t : ℝ) ≤ I.rho2 * 2 :=
        mul_le_mul_of_nonneg_left htRealTwo I.rho2_nonneg
      nlinarith
    rw [hlowerFormula, hrounded] at htScaled
    rw [haggregate]
    change
      I.c * (t : ℝ) + I.rho2 / 2 * (t : ℝ) <
        (I.c + I.rho1) * p1 + (I.c + I.rho2) * p2
    nlinarith

/-- K40(a): a strict PC1 Hoffman witness cannot contain the source.
This statement is valid for every `q≥1` in the `m=1` regime. -/
theorem PC1CutWitness.source_not_mem
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc) :
    I.source ∉ W.set := by
  intro hs
  let kt : ℤ := ((thinExits X W.set).card : ℤ)
  let km : ℤ := ((midExits X W.set).card : ℤ)
  let B : ℤ := ∑ v ∈ W.set, absorbedSupply tail head I v
  let L : ℤ :=
    ∑ a ∈ inCut tail head W.set, X.undiscountedLower a
  have hkt : 0 ≤ kt := by
    dsimp [kt]
    omega
  have hkm : 1 ≤ km := by
    dsimp [km]
    exact W.one_le_mid_count X capArc hcapMid
  have hq : 1 ≤ I.q := I.one_le_q
  have hc : 0 < I.c := I.e2_pos
  have hrho : I.rho2 < I.c := I.rho2_lt_c
  have hfinite :
      ∀ a ∈ outCut tail head W.set, X.Thin a ∨ X.Mid a :=
    W.exit_thin_or_mid X capArc hcapMid
  have houtNonempty : (outCut tail head W.set).Nonempty :=
    ⟨capArc, W.designated_exit⟩
  have hmass := X.finiteCap_outMass_lt W.set houtNonempty hfinite
  have hcEq := I.c_eq_d3_of_m_eq_one hm
  change
    (∑ a ∈ outCut tail head W.set, X.aggregate a) <
      (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 at hmass
  rw [← hcEq, I.d2_eq_c_add_rho2] at hmass
  have hcapSum := W.upper_sum X capArc hcapMid
  change
    (∑ a ∈ outCut tail head W.set,
        (pc1Upper X capArc a).getD 0) =
      kt + km * (I.q + 1) - I.q at hcapSum
  have hviol :
      kt + km * (I.q + 1) - I.q + 1 ≤ B + L := by
    rw [← hcapSum]
    exact W.violation
  have hviolReal :
      (kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
          (I.q : ℝ) + 1 ≤
        (B : ℝ) + (L : ℝ) := by
    exact_mod_cast hviol
  have hInNonneg :
      0 ≤ ∑ a ∈ inCut tail head W.set, X.aggregate a :=
    Finset.sum_nonneg fun a _ => (X.isFractional tail head).1 a
  have hnoBad :
      ¬ I.c *
          ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
            (I.q : ℝ) + 1) <
        (kt : ℝ) * I.c +
          (km : ℝ) * (I.c + I.rho2) := by
    intro hbad
    have hqReal : (1 : ℝ) ≤ (I.q : ℝ) := by
      exact_mod_cast hq
    have hkmReal : (1 : ℝ) ≤ (km : ℝ) := by
      exact_mod_cast hkm
    have hprod :
        0 ≤ ((I.q : ℝ) - 1) * ((km : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hcoef :
        (km : ℝ) ≤
          (I.q : ℝ) * ((km : ℝ) - 1) + 1 := by
      nlinarith
    have hcoefScaled :
        I.c * (km : ℝ) ≤
          I.c * ((I.q : ℝ) * ((km : ℝ) - 1) + 1) :=
      mul_le_mul_of_nonneg_left hcoef hc.le
    have hrhoScaled :
        (km : ℝ) * I.rho2 < (km : ℝ) * I.c :=
      mul_lt_mul_of_pos_left hrho (by linarith)
    nlinarith
  by_cases hsupport :
      ∃ a ∈ inCut tail head W.set,
        X.undiscountedLower a ≠ 0
  · have hlower :=
      X.c_mul_sum_undiscountedLower_lt_sharp
        hdec (inCut tail head W.set) hsupport
    change
      I.c * (L : ℝ) <
        (∑ a ∈ inCut tail head W.set, X.aggregate a) -
          I.rho1 *
            ∑ a ∈ inCut tail head W.set, X.normalized 0 a at hlower
    have hp1Nonneg :
        0 ≤ ∑ a ∈ inCut tail head W.set, X.normalized 0 a :=
      Finset.sum_nonneg fun a _ => X.normalized_nonneg 0 a
    have hrhoP1 :
        0 ≤ I.rho1 *
          ∑ a ∈ inCut tail head W.set, X.normalized 0 a :=
      mul_nonneg I.rho1_nonneg hp1Nonneg
    have hcarrier :=
      X.c_mul_absorbedSupply_le_cut_of_source_mem hm W.set hs
    change
      I.c * (B : ℝ) ≤
        (∑ a ∈ outCut tail head W.set, X.aggregate a) -
          ∑ a ∈ inCut tail head W.set, X.aggregate a at hcarrier
    have hviolScaled :
        I.c *
            ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
              (I.q : ℝ) + 1) ≤
          I.c * ((B : ℝ) + (L : ℝ)) :=
      mul_le_mul_of_nonneg_left hviolReal hc.le
    have hbad :
        I.c *
            ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
              (I.q : ℝ) + 1) <
          (kt : ℝ) * I.c +
            (km : ℝ) * (I.c + I.rho2) := by
      nlinarith
    exact hnoBad hbad
  · push Not at hsupport
    have hLzero : L = 0 := by
      dsimp [L]
      apply Finset.sum_eq_zero
      intro a ha
      exact hsupport a ha
    have hcarrier :=
      X.c_mul_absorbedSupply_le_cut_of_source_mem hm W.set hs
    change
      I.c * (B : ℝ) ≤
        (∑ a ∈ outCut tail head W.set, X.aggregate a) -
          ∑ a ∈ inCut tail head W.set, X.aggregate a at hcarrier
    rw [hLzero] at hviolReal
    have hviolScaled :
        I.c *
            ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
              (I.q : ℝ) + 1) ≤
          I.c * (B : ℝ) := by
      have hscaled :=
        mul_le_mul_of_nonneg_left hviolReal hc.le
      simpa using hscaled
    have hbad :
        I.c *
            ((kt : ℝ) + (km : ℝ) * ((I.q : ℝ) + 1) -
              (I.q : ℝ) + 1) <
          (kt : ℝ) * I.c +
            (km : ℝ) * (I.c + I.rho2) := by
      nlinarith
    exact hnoBad hbad

/-- K40(b): if the designated exit enters the target-unreachable region,
a witness set cannot contain that entire region. -/
theorem PC1CutWitness.not_unreachableRegion_subset
    (X : K3FractionalFlow tail head I)
    (capArc : A)
    (W : PC1CutWitness X capArc)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2)) :
    ¬unreachableRegion
        (tail := tail) (head := head) (I.terminal 2) ⊆ W.set := by
  intro hsubset
  have hcut := Finset.mem_filter.mp W.designated_exit
  exact hcut.2.2 (hsubset hhead)

theorem target_not_mem_unreachableRegion (target : V) :
    target ∉
      unreachableRegion (tail := tail) (head := head) target := by
  classical
  intro hmem
  have hunreachable := (Finset.mem_filter.mp hmem).2
  exact hunreachable Relation.ReflTransGen.refl

/-- K40(c): at `m=q=1`, a PC1 witness cannot be contained in the
third-terminal-unreachable region.  The proof uses the z-free per-entry
cost and enumerates all four placements of `t₁,t₂`. -/
theorem PC1CutWitness.not_subset_unreachableRegion
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (capArc : A) (hcapMid : X.Mid capArc)
    (W : PC1CutWitness X capArc) :
    ¬W.set ⊆
      unreachableRegion
        (tail := tail) (head := head) (I.terminal 2) := by
  intro hsubset
  have hs : I.source ∉ W.set :=
    W.source_not_mem X hdec hm capArc hcapMid
  have ht3 : I.terminal 2 ∉ W.set := by
    intro ht3
    exact target_not_mem_unreachableRegion
      (tail := tail) (head := head) (I.terminal 2) (hsubset ht3)
  let kt : ℤ := ((thinExits X W.set).card : ℤ)
  let km : ℤ := ((midExits X W.set).card : ℤ)
  let B : ℤ := ∑ v ∈ W.set, absorbedSupply tail head I v
  let L : ℤ :=
    ∑ a ∈ inCut tail head W.set, X.undiscountedLower a
  have hkt : 0 ≤ kt := by
    dsimp [kt]
    omega
  have hkm : 1 ≤ km := by
    dsimp [km]
    exact W.one_le_mid_count X capArc hcapMid
  have hktReal : (0 : ℝ) ≤ (kt : ℝ) := by
    exact_mod_cast hkt
  have hkmReal : (1 : ℝ) ≤ (km : ℝ) := by
    exact_mod_cast hkm
  have hc : 0 < I.c := I.e2_pos
  have hrhoOrder : I.rho2 ≤ I.rho1 :=
    I.rho2_le_rho1_of_m_q_eq_one hm hq
  have hrho1c : I.rho1 < I.c := I.rho1_lt_c
  have hfinite :
      ∀ a ∈ outCut tail head W.set, X.Thin a ∨ X.Mid a :=
    W.exit_thin_or_mid X capArc hcapMid
  have houtNonempty : (outCut tail head W.set).Nonempty :=
    ⟨capArc, W.designated_exit⟩
  have hmass := X.finiteCap_outMass_lt W.set houtNonempty hfinite
  have hcEq := I.c_eq_d3_of_m_eq_one hm
  change
    (∑ a ∈ outCut tail head W.set, X.aggregate a) <
      (kt : ℝ) * I.d3 + (km : ℝ) * I.d2 at hmass
  rw [← hcEq, I.d2_eq_c_add_rho2] at hmass
  have hcapSum := W.upper_sum X capArc hcapMid
  change
    (∑ a ∈ outCut tail head W.set,
        (pc1Upper X capArc a).getD 0) =
      kt + km * (I.q + 1) - I.q at hcapSum
  rw [hq] at hcapSum
  norm_num at hcapSum
  have hviol :
      kt + 2 * km ≤ B + L := by
    have h := W.violation
    rw [hcapSum] at h
    omega
  have hBnonpos : B ≤ 0 := by
    dsimp [B]
    exact absorbedSupply_sum_nonpos_of_source_not_mem W.set hs
  have hsupport :
      ∃ a ∈ inCut tail head W.set,
        X.undiscountedLower a ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hLzero : L = 0 := by
      dsimp [L]
      apply Finset.sum_eq_zero
      intro a ha
      exact hnone a ha
    omega
  have hzfree :
      ∀ a ∈ inCut tail head W.set, X.commodity 2 a = 0 := by
    intro a ha
    have hheadW : head a ∈ W.set :=
      (Finset.mem_filter.mp ha).2.2
    exact flow_zero_of_head_unreachable
      (tail := tail) (head := head) (hdec 2) (hsubset hheadW)
  have hpoint :
      ∀ a ∈ inCut tail head W.set,
        I.c * (X.undiscountedLower a : ℝ) +
            (I.rho2 / 2) * (X.undiscountedLower a : ℝ) ≤
          X.aggregate a := by
    intro a ha
    by_cases hzero : X.undiscountedLower a = 0
    · rw [hzero]
      norm_num
      exact (X.isFractional tail head).1 a
    · exact le_of_lt
        (X.zfree_entry_cost hdec hm hq a (hzfree a ha)
          (lt_of_le_of_ne (X.undiscountedLower_nonneg a)
            (Ne.symm hzero)))
  obtain ⟨supportArc, hsupportArc, hsupportNonzero⟩ := hsupport
  have hsupportPositive :
      0 < X.undiscountedLower supportArc :=
    lt_of_le_of_ne (X.undiscountedLower_nonneg supportArc)
      (Ne.symm hsupportNonzero)
  have hcostRaw :
      (∑ a ∈ inCut tail head W.set,
          (I.c * (X.undiscountedLower a : ℝ) +
            (I.rho2 / 2) * (X.undiscountedLower a : ℝ))) <
        ∑ a ∈ inCut tail head W.set, X.aggregate a := by
    apply Finset.sum_lt_sum hpoint
    exact ⟨supportArc, hsupportArc,
      X.zfree_entry_cost hdec hm hq supportArc
        (hzfree supportArc hsupportArc) hsupportPositive⟩
  have hcost :
      I.c * (L : ℝ) + (I.rho2 / 2) * (L : ℝ) <
        ∑ a ∈ inCut tail head W.set, X.aggregate a := by
    dsimp [L]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact hcostRaw
  have hcross :=
    X.inCut_aggregate_eq_absorbed_source_out hm W.set hs
  change
    (∑ a ∈ inCut tail head W.set, X.aggregate a) =
      (∑ a ∈ outCut tail head W.set, X.aggregate a) -
        I.c * (B : ℝ) +
        I.rho1 * (if I.terminal 0 ∈ W.set then 1 else 0) +
        I.rho2 * (if I.terminal 1 ∈ W.set then 1 else 0) at hcross
  have hBformula :=
    absorbedSupply_sum_of_source_not_mem
      (tail := tail) (head := head) (I := I) W.set hs
  change
    B =
      -((if I.terminal 0 ∈ W.set then I.q else 0) +
        (if I.terminal 1 ∈ W.set then 1 else 0) +
        (if I.terminal 2 ∈ W.set then 1 else 0)) at hBformula
  have hcoeffNonneg : 0 ≤ I.c + I.rho2 / 2 := by
    nlinarith [I.rho2_nonneg]
  have hkmC : I.c ≤ (km : ℝ) * I.c :=
    by
      have h := mul_le_mul_of_nonneg_right hkmReal hc.le
      nlinarith
  have hktRho : 0 ≤ (kt : ℝ) * I.rho2 :=
    mul_nonneg hktReal I.rho2_nonneg
  by_cases ht1 : I.terminal 0 ∈ W.set
  · by_cases ht2 : I.terminal 1 ∈ W.set
    · simp [hq, ht1, ht2, ht3] at hBformula
      simp [ht1, ht2] at hcross
      rw [hBformula] at hcross
      norm_num at hcross
      have hL :
          (kt : ℝ) + 2 * (km : ℝ) + 2 ≤ (L : ℝ) := by
        have : kt + 2 * km + 2 ≤ L := by omega
        exact_mod_cast this
      have hLscaled :=
        mul_le_mul_of_nonneg_left hL hcoeffNonneg
      have hupper :
          (I.c + I.rho2 / 2) * (L : ℝ) <
            (kt : ℝ) * I.c +
              (km : ℝ) * (I.c + I.rho2) +
              2 * I.c + I.rho1 + I.rho2 := by
        nlinarith
      have hbad := hLscaled.trans_lt hupper
      ring_nf at hbad
      have hbadSimple :
          I.c * (km : ℝ) < I.rho1 := by
        nlinarith [hktRho, I.rho2_nonneg]
      nlinarith
    · simp [hq, ht1, ht2, ht3] at hBformula
      simp [ht1, ht2] at hcross
      rw [hBformula] at hcross
      norm_num at hcross
      have hL :
          (kt : ℝ) + 2 * (km : ℝ) + 1 ≤ (L : ℝ) := by
        have : kt + 2 * km + 1 ≤ L := by omega
        exact_mod_cast this
      have hLscaled :=
        mul_le_mul_of_nonneg_left hL hcoeffNonneg
      have hupper :
          (I.c + I.rho2 / 2) * (L : ℝ) <
            (kt : ℝ) * I.c +
              (km : ℝ) * (I.c + I.rho2) +
              I.c + I.rho1 := by
        nlinarith
      have hbad := hLscaled.trans_lt hupper
      ring_nf at hbad
      have hbadSimple :
          I.c * (km : ℝ) < I.rho1 := by
        nlinarith [hktRho, I.rho2_nonneg]
      nlinarith
  · by_cases ht2 : I.terminal 1 ∈ W.set
    · simp [hq, ht1, ht2, ht3] at hBformula
      simp [ht1, ht2] at hcross
      rw [hBformula] at hcross
      norm_num at hcross
      have hL :
          (kt : ℝ) + 2 * (km : ℝ) + 1 ≤ (L : ℝ) := by
        have : kt + 2 * km + 1 ≤ L := by omega
        exact_mod_cast this
      have hLscaled :=
        mul_le_mul_of_nonneg_left hL hcoeffNonneg
      have hupper :
          (I.c + I.rho2 / 2) * (L : ℝ) <
            (kt : ℝ) * I.c +
              (km : ℝ) * (I.c + I.rho2) +
              I.c + I.rho2 := by
        nlinarith
      have hbad := hLscaled.trans_lt hupper
      ring_nf at hbad
      nlinarith [I.rho2_lt_c]
    · simp [hq, ht1, ht2, ht3] at hBformula
      simp [ht1, ht2] at hcross
      rw [hBformula] at hcross
      norm_num at hcross
      have hL :
          (kt : ℝ) + 2 * (km : ℝ) ≤ (L : ℝ) := by
        have : kt + 2 * km ≤ L := by omega
        exact_mod_cast this
      have hLscaled :=
        mul_le_mul_of_nonneg_left hL hcoeffNonneg
      have hupper :
          (I.c + I.rho2 / 2) * (L : ℝ) <
            (kt : ℝ) * I.c +
              (km : ℝ) * (I.c + I.rho2) := by
        nlinarith
      have hbad := hLscaled.trans_lt hupper
      ring_nf at hbad
      nlinarith

/-- K40, consolidated: every PC1 witness lies in the residual crossing
class. -/
theorem pc1_preliminary_witness_classes
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i))
    (hm : I.m = 1) (hq : I.q = 1)
    (capArc : A) (hcapMid : X.Mid capArc)
    (hhead :
      head capArc ∈
        unreachableRegion
          (tail := tail) (head := head) (I.terminal 2))
    (W : PC1CutWitness X capArc) :
    I.source ∉ W.set ∧
      ¬unreachableRegion
          (tail := tail) (head := head) (I.terminal 2) ⊆ W.set ∧
      ¬W.set ⊆
          unreachableRegion
            (tail := tail) (head := head) (I.terminal 2) := by
  exact ⟨W.source_not_mem X hdec hm capArc hcapMid,
    W.not_unreachableRegion_subset X capArc hhead,
    W.not_subset_unreachableRegion X hdec hm hq capArc hcapMid⟩

end Msverify
