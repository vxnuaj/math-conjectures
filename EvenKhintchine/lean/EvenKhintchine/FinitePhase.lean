import EvenKhintchine.AllOdd
import Mathlib.Analysis.Calculus.DSlope

/-! The simple zero of the gap gives two-sided separation also at each fixed length. -/
noncomputable section
namespace EK.Transition
open Filter Topology Set Real
variable {n m k : ℕ} {p q b B : ℝ}

theorem exponent_deriv (a : Fin n → ℝ) (hp : 0 < p) :
    DifferentiableAt ℝ (moment a) p := by
  unfold moment
  apply DifferentiableAt.div_const
  apply DifferentiableAt.fun_sum
  intro z _
  by_cases h : value a z = 0
  · refine (differentiableAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hp] with t ht
    simp [h,zero_rpow (ne_of_gt ht)]
  exact (HasDerivAt.const_rpow (abs_pos.mpr h) (hasDerivAt_id' p)).differentiableAt

theorem fixed_upper_gap (hm : 2 ≤ m) (hq : Crossing m q) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Ioo (2:ℝ) 3,
      |Lattice.gap m p| ≤ (p-2)*|p-q| * C := by
  let g := Lattice.gap m
  have hd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ g x :=
    (exponent_deriv _ hx).sub (exponent_deriv _ hx)
  have h0 : g 2 = 0 := by
    rw [show g = Lattice.gap m from rfl,Lattice.gap,second,second,
      flat_unit (by omega),flat_unit (by omega),sub_self]
  have hq0 := hq.inside.1
  have h1 : dslope g 2 q = 0 := by
    rw [dslope_of_ne g hq0.ne',slope_def_field,h0]
    simp [g,Lattice.gap,hq.tie]
  let f := dslope (dslope g 2) q
  have hc : ContinuousOn f (Icc (2:ℝ) 3) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hh := hd x (by linarith [hx.1])
    rcases eq_or_ne x q with rfl|h
    · exact continuousAt_dslope_same.mpr ((differentiableAt_dslope_of_ne hq0.ne').mpr hh)
    apply (continuousAt_dslope_of_ne h).mpr
    rcases eq_or_ne x 2 with rfl|h'
    · exact continuousAt_dslope_same.mpr hh
    exact (continuousAt_dslope_of_ne h').mpr hh.continuousAt
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (2:ℝ) ≤ 3)) hc.abs
  refine ⟨|f y|+1,by positivity,fun p hp => ?_⟩
  have hu : |f p| ≤ |f y| := hy (Ioo_subset_Icc_self hp)
  have he : Lattice.gap m p = (p-2)*(p-q)*f p := by
    rw [mul_assoc,← smul_eq_mul (p-q),show f=dslope (dslope g 2) q from rfl,
      sub_smul_dslope_of_zero h1,← smul_eq_mul,sub_smul_dslope_of_zero h0]
  rw [he,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hp.1)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_nonneg.mpr hp.1.le) (abs_nonneg _))

theorem finite_separation (k : ℕ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ q, Crossing (lengthE k) q → separatedBy k q b B := by
  have hm : 2 ≤ lengthE k := by unfold lengthE;omega
  have hl := level_pos k
  have hz := Lattice.zero_pos hm (even_E k)
  obtain ⟨r,hr,-⟩ := Lattice.all_crossing hm (even_E k)
  obtain ⟨C,hC,h⟩ := fixed_upper_gap hm hr
  have hn : 0 < lengthO k := by unfold lengthO;omega
  refine ⟨Lattice.atZero (lengthE k)/(108*level k),(lengthO k:ℝ)^2*C/level k,
    by positivity,by positivity,?_⟩
  intro q hq p hp
  have he : q=r := (hr.unique hq.inside.1 hq.inside.2).mp hq.tie
  subst q
  have ht := sub_pos.mpr hp.1
  have hU := hp.2
  have h1 : 1 ≤ Lattice.factor (p-2) := by
    unfold Lattice.factor Lattice.r;nlinarith
  have h2 : (lengthE k:ℝ)^(p/2) ≤ (lengthO k:ℝ)^2 := by
    have h3 : (1:ℝ) ≤ lengthE k := by exact_mod_cast (show 1 ≤ lengthE k by omega)
    rw [← Real.rpow_two]
    exact (rpow_le_rpow_of_exponent_le h3 (by linarith : p/2 ≤ 2)).trans
      (rpow_le_rpow (by positivity) (by unfold lengthO;push_cast;linarith) (by norm_num))
  constructor
  · have hh := (Lattice.separation hm (even_E k) hr hp.1 hp.2.le).trans
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    change _ ≤ (lengthO k:ℝ)^2*|Lattice.gap (lengthE k) p|
    apply le_trans _ hh
    unfold phaseDistance
    field_simp
    exact le_mul_of_one_le_right (abs_nonneg _) h1
  intro _
  exact (mul_le_mul_of_nonneg_left (h p hp) (sq_nonneg (lengthO k:ℝ))).trans_eq (by
    unfold phaseDistance;field_simp)

theorem separatedBy.weaken {b' B' : ℝ} (h : separatedBy k q b B)
    (hb : b' ≤ b) (hB : B ≤ B') : separatedBy k q b' B' := by
  intro p hp
  have ht := sub_nonneg.mpr hp.1.le
  have hz := phaseDistance_nn k q p
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hz) ht) (h p hp).1,
    fun hx => le_trans ((h p hp).2 hx)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB hz) ht)⟩

theorem all_separation :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ k q, Crossing (lengthE k) q → separatedBy k q b B := by
  let P (l : ℕ) := ∃ b B : ℝ, 0 < b ∧ 0 < B ∧
    ∀ k ≥ l, ∀ q, Crossing (lengthE k) q → separatedBy k q b B
  obtain ⟨b,B,hb,hB,hh⟩ := phase_separation
  obtain ⟨K,hK⟩ := eventually_atTop.1 hh
  have h0 : P 0 := by
    refine Nat.decreasingInduction (motive:=fun i _ => P i) ?_
      (show P K from ⟨b,B,hb,hB,hK⟩) (Nat.zero_le K)
    intro j _ hj
    obtain ⟨u,v,hu,hv,hs⟩ := hj
    obtain ⟨x,y,hx,hy,ht⟩ := finite_separation j
    refine ⟨min u x,max v y,lt_min hu hx,lt_max_of_lt_left hv,?_⟩
    intro k hk q hq
    rcases hk.eq_or_lt with rfl|hk
    · exact (ht _ hq).weaken (min_le_right ..) (le_max_right ..)
    exact (hs _ hk _ hq).weaken (min_le_left ..) (le_max_left ..)
  obtain ⟨x,y,hx,hy,ht⟩ := h0
  exact ⟨x,y,hx,hy,fun k => ht k (Nat.zero_le _)⟩

end EK.Transition
