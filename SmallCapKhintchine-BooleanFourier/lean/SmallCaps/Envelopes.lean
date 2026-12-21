import SmallCaps.Expansions
import SmallCaps.Inverse
import SmallCaps.Sharp
import SmallCaps.LargeCap
import SmallCaps.Numerical
import SmallCaps.Transfer
import SmallCaps.TiltCube
import SmallCaps.Specification
import SmallCaps.EnvelopeProfiles
import SmallCaps.RecoveryConstants
import SmallCaps.OddEndpoint
import SmallCaps.DimensionTilt
import SmallCaps.CallOptimum
import SmallCaps.CallRefinement
import SmallCaps.CallLimits
import SmallCaps.TiltInterval
import SmallCaps.SaddleCheck
import SmallCaps.GrahamTilt
import SmallCaps.TailIntegral
import SmallCaps.TailInverse
import SmallCaps.TailConvention
import SmallCaps.PinelisInterval
import SmallCaps.PinelisRobust
import SmallCaps.SwitchExact
import SmallCaps.OddCrossing
import SmallCaps.InverseTheorem
import SmallCaps.InverseSharp
import SmallCaps.InverseRate
import SmallCaps.InverseIntegral
import SmallCaps.GridAtom
import SmallCaps.GridDeficit
import SmallCaps.GridEquality
import SmallCaps.GridSharp
import SmallCaps.GridCurves
import SmallCaps.MassInterior
import SmallCaps.BoundaryLaw
import SmallCaps.BoundaryInner
import SmallCaps.MassCrossover
import SmallCaps.FourierSaturation
import SmallCaps.VoteSharp
import SmallCaps.RowExamples
import SmallCaps.FirstValues
import SmallCaps.FirstSigned
import SmallCaps.ChowStrict
import SmallCaps.ChowValues
import SmallCaps.DensityHamming

/-! The original pair of problems and the first-moment development. See SmallCaps.Specification for just the original statement. -/

noncomputable section
namespace SmallCaps

open Real
variable {m r : ℕ} {b θ : ℝ}

/-- Corollary on the two influence problems, expressed using the actual
Boolean supremum. No envelope or Gaussian estimate is a hypothesis. -/
theorem influence_value (ho : Odd m) (hsize : 28000 ≤ m) (hθ : Finterval m θ) :
    IsLUB (influenceSet θ) (sSup (Fset θ)) ∧
    IsLUB (monotoneSet θ) (sSup (Fset θ)) := by
  obtain ⟨t,ht,_⟩ := ((explicit_both ho hsize).2 θ hθ).1
  have hf := explicit_F ho hsize hθ ht
  have hne : (Fset θ).Nonempty :=
    ⟨_, (good_inclusions θ).1 (good_flat (odd_two ho) hθ.1)⟩
  rw [hf.1.csSup_eq hne]
  exact influence_corollary hf

/-- The width-exclusion theorem for signs, with the upper and rigidity
statements for every bounded competitor in the same exclusion region. -/
theorem explicit_vote_exclusions (ho : Odd m) (hsize : 28000*(1+r) ≤ m)
    (hθ : Finterval m θ) :
    let j := m+2+2*r
    (∃! t, slope m θ t) ∧ ∀ t, slope m θ t →
      IsLUB (outsideFset m j θ) (max (V j) (J m θ t)) ∧
      (max (V j) (J m θ t) ∈ outsideFset m j θ ↔ J m θ t ≤ V j) ∧
      ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
        (∀ k, omitted m j k → ∀ g, majority k g → u k/2 ≤ E (fun x => |f x - g x|)) →
        W f ≤ max (V j) (J m θ t) ∧
        (W f = max (V j) (J m θ t) ↔ majority j f ∧ J m θ t ≤ V j) := by
  have d := explicit_band ho hsize
  refine ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hθ.1) hθ.2, ?_⟩
  intro t ht
  obtain ⟨hl,hm,_⟩ := d.outside_F hθ ht
  refine ⟨hl,hm,?_⟩
  intro n f hf hc hout
  exact classify (d.dichotomy_F hθ ht hf hc (outsideF_iff.mpr hout))
    (majorValue d.band.right f)

/-- Excluded widths with literal Euclidean radii on all signed centers. -/
theorem explicit_flat_exclusions (ho : Odd m) (hsize : 28000*(1+r) ≤ m)
    (hb : Kinterval m b) :
    let j := m+2+2*r
    IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
    (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
    ∀ {n : ℕ} (a : Vec n), unitCap a b →
      (∀ k, omitted m j k → ∀ c, flat k c → 1/(2*√(k:ℝ)) ≤ √(normSq (a-c))) →
      moment a ≤ max (M j) (G m b) ∧
      (moment a = max (M j) (G m b) ↔ flat j a ∧ G m b ≤ M j) := by
  obtain ⟨hl,hm,he⟩ := explicit_signed ho hsize hb
  refine ⟨hl,hm,?_⟩
  intro n a hc hout
  have h := (outsideK_iff hc.1).mpr hout
  exact ⟨hl.1 ⟨n,a,hc,h,rfl⟩,he a hc h⟩

/-- A center in the competitor's own ambient dimension, including signs. -/
theorem recovery_center (ho : Odd m) (hsize : 56000 ≤ m) (hb : Kinterval m b)
    {n : ℕ} (a : Vec n) (ha : unitCap a b)
    (hs : max (M (m+4)) (G m b) < moment a) :
    ∃ c, flat (m+2) c ∧ normSq (a-c) ≤ 4*(M (m+2)-moment a)/M (m+2) := by
  apply (flat_metric_iff ha.1 (by omega : 0 < m+2) _).mp
  exact ((explicit_recovery ho hsize).1 b hb).2.2.2 a ha hs

open Filter Topology Asymptotics

/-- The half-open signed intervals cover the full punctured interval below
any given odd contact. Equality at the lower endpoint belongs to this cell. -/
theorem find_Kinterval (ho : Odd m) (hb : 0 < b) (hm : b < 1 / √(m:ℝ)) :
    ∃ j, m ≤ j ∧ Odd j ∧ Kinterval j b := by
  by_contra hf
  have hi (l : ℕ) : b < 1 / √((m+2*l:ℕ):ℝ) := by
    induction l with
    | zero => simpa only [mul_zero,add_zero] using hm
    | succ l ih =>
      rw [show m+2*l.succ=m+2*l+2 by omega]
      by_contra! h
      exact hf ⟨_,by omega,odd_shift ho l,h,ih⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (1/b^2)
  let k := m + 2*l
  have hk : 0 < k := (odd_shift ho l).pos
  have h₁ : 1 / b^2 < (k:ℝ) := hl.trans_le (Nat.cast_le.mpr (show l ≤ k by unfold k; omega))
  have h₂ : b < 1 / √(k:ℝ) := hi l
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < b^2)] at h₁
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < √(k:ℝ))] at h₂
  have hs := pow_le_pow_left₀ (by positivity) h₂.le 2
  rw [mul_pow, sq_sqrt (by positivity)] at hs
  linarith only [h₁,hs]

theorem K_uniform_error (hb : 0 < b) (hl : b < 1 / √(28001:ℝ)) :
    |sSup (Kset b) - c₀*(1+b^2/4)| ≤ 9*b^4 := by
  obtain ⟨j,hj,ho,hh⟩ := find_Kinterval (m:=28001) ⟨14000,rfl⟩ hb (by simpa using hl)
  exact (explicit_errors ho (by omega)).1 _ hh

/-- Both expansions at zero from the right, with the factor c₀ outside
the parentheses in the signed expansion. Neither cap has an index premise. -/
theorem small_cap_expansions :
    ((fun b : ℝ => sSup (Kset b) / c₀ - (1 + b^2/4)) =O[𝓝[>] (0:ℝ)] (fun b => b^4)) ∧
    ((fun θ : ℝ => sSup (Fset θ) - (2/Real.pi + θ^2/2)) =O[𝓝[>] (0:ℝ)] (fun θ => θ^4)) := by
  constructor
  · apply IsBigO.of_bound (9/c₀)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 / √(28001:ℝ) by positivity)] with b hb
    have hc : 0 < c₀ := by unfold c₀; positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ b^4),
      div_sub' hc.ne', abs_div, abs_of_pos hc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (K_uniform_error hb.1 hb.2) hc.le
  · apply IsBigO.of_bound 36
    filter_upwards [Ioo_mem_nhdsGT (u_pos (show 0 < 28001 by decide))] with θ hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ θ^4)]
    have h := F_uniform_error hθ.1 hθ.2
    rwa [c₀, sq_sqrt (by positivity)] at h
end SmallCaps
