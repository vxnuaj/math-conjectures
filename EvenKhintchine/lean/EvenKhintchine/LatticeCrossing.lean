import EvenKhintchine.LatticeFormula
import EvenKhintchine.Costs

/-! Single crossing for consecutive even and odd profiles, at every length. -/
noncomputable section
namespace EK.Lattice
open Real Set Transition Topology Filter
variable {m : ℕ} {p q : ℝ}

theorem score_gap (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) :
    score m (p-2) = (2*(m:ℝ)^(p/2)/(factor (p-2)*(p-2))) * gap m p := by
  have h0 := sub_pos.mpr hp
  have hf := factor_pos h0
  have h := gap_formula hm he h0
  rw [show p-2+2=p by ring,show r (p-2)=p/2 by unfold r;ring] at h
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),h,mul_comm]

theorem score_sign (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) :
    (score m (p-2) < 0 ↔ gap m p < 0) ∧ (0 < score m (p-2) ↔ 0 < gap m p) := by
  have h0 := sub_pos.mpr hp
  have hf := factor_pos h0
  rw [score_gap hm he hp]
  have hh : 0 < 2*(m:ℝ)^(p/2)/(factor (p-2)*(p-2)) := by positivity
  simpa only [mul_zero, and_self] using And.intro (mul_lt_mul_iff_right₀ hh (b:=gap m p) (c:=0)) (mul_lt_mul_iff_right₀ hh (b:=0) (c:=gap m p))

theorem band_positive (hm : 0 < m) (h : Strip.Band (m+1) p) : 0 < gap m p := by
  let j : Fin (m+1) := 0
  obtain ⟨hu,hf⟩ := Strip.sharp (by omega) h (pad j) (pad_unit hm j)
  rw [gap,← pad_value j,sub_pos]
  refine hu.lt_of_ne (fun he => ?_)
  have hh := hf.mp he j
  rw [pad,if_pos rfl,abs_zero] at hh
  exact (by positivity : 0 < 1/√(↑(m+1:ℕ):ℝ)).ne hh

theorem cont_gap (m : ℕ) : ContinuousOn (gap m) (Icc (2+1/64:ℝ) 3) := by
  have h (j : ℕ) : ContinuousOn (moment (flat j)) (Icc (2+1/64:ℝ) 3) := by
    unfold moment
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.rpow continuousOn_id (by
      intro p hp
      exact .inr (show 0 < p by linarith [hp.1]))
  exact (h _).sub (h _)

/-- The two candidates cross exactly once in every odd dimension at least three. -/
theorem all_crossing (hm : 2 ≤ m) (he : Even m) :
    ∃ q, Crossing m q ∧ 2+1/64 < q ∧ 1/42000 < (3-q)*Strip.height (m+1) := by
  have hp := zero_pos hm he
  have hl : gap m (2+1/64) < 0 := by
    apply (score_sign hm he (by norm_num)).1.mp
    exact (score_small he hm (by norm_num) (by norm_num)).trans_lt (by
      linarith only [hp])
  have hu := band_positive (by omega : 0 < m) (Strip.band_three _)
  obtain ⟨q,hq,ht⟩ := intermediate_value_Icc (by norm_num : (2+1/64:ℝ) ≤ 3)
    (cont_gap m) (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  have h1 := hq.1.lt_of_ne (by rintro rfl;exact hl.ne ht)
  have h2 := hq.2.lt_of_ne (by rintro rfl;exact hu.ne' ht)
  have h0 : 2 < q := by linarith
  have hz : score m (q-2) = 0 := by rw [score_gap hm he h0,ht,mul_zero]
  refine ⟨q,⟨⟨h0,h2⟩,?_,sub_eq_zero.mp ht,?_⟩,h1,?_⟩
  · intro p hp h
    have hh := score_lt he hm (sub_pos.mpr hp) (by linarith : p-2 < q-2) (by linarith)
    rw [hz] at hh
    exact sub_neg.mp ((score_sign hm he hp).1.mp hh)
  · intro p h hu
    have hh := score_lt he hm (sub_pos.mpr h0) (by linarith : q-2 < p-2) (by linarith)
    rw [hz] at hh
    exact sub_pos.mp ((score_sign hm he (h0.trans h)).2.mp hh)
  · by_contra! h
    exact (band_positive (by omega : 0 < m) ⟨h0,h2.le,h⟩).ne' ht

theorem separation (hm : 2 ≤ m) (he : Even m) (h : Crossing m q) (hp : 2 < p) (hu : p ≤ 3) :
    atZero m*factor (p-2)*(p-2)*|p-q|/108 ≤ (m:ℝ)^(p/2)*|gap m p| := by
  have hz : score m (q-2) = 0 := by rw [score_gap hm he h.inside.1,gap,h.tie,sub_self,mul_zero]
  have hh : 2*atZero m*(|p-q|/108) ≤ |score m (p-2)| := by
    have hq := h.inside
    rcases lt_trichotomy p q with hl|rfl|hl
    · have hd := score_diff he hm (sub_pos.mpr hp) (by linarith : p-2 < q-2)
        (by linarith [hq.2])
      rw [hz] at hd
      rw [abs_of_neg (sub_neg.mpr hl)]
      exact le_trans (by linarith only [hd]) (neg_le_abs _)
    · simp
    · have hd := score_diff he hm (sub_pos.mpr hq.1) (by linarith : q-2 < p-2) (by linarith)
      rw [hz] at hd
      rw [abs_of_pos (sub_pos.mpr hl)]
      exact le_trans (by linarith only [hd]) (le_abs_self _)
  have h0 := sub_pos.mpr hp
  have hf := factor_pos h0
  rw [score_gap hm he hp,abs_mul,abs_of_pos (by positivity :
    0 < 2*(m:ℝ)^(p/2)/(factor (p-2)*(p-2)))] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem entropy_separation (hm : 2 ≤ m) (he : Even m) :
    entropy (flat (m+1)) + atZero m/(100*m) ≤ entropy (flat m) := by
  have hd : HasDerivAt (gap m) (entropy (flat (m+1))-entropy (flat m)) 2 :=
    (deriv_moment _).sub (deriv_moment _)
  have hg : gap m 2 = 0 := by
    rw [gap,second,second,flat_unit (by omega),flat_unit (by omega),sub_self]
  have h1 : Continuous (fun q => 2*(m:ℝ)^(r q)) := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    unfold r;fun_prop (disch := positivity)
  have h2 : Continuous factor := by unfold factor r;fun_prop
  have hh : 2*(m:ℝ)^(r 0)*(entropy (flat (m+1))-entropy (flat m)) ≤
      factor 0 * (-(2*atZero m)/100) := by
    apply le_of_tendsto_of_tendsto
      ((h1.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.mul hd.tendsto_slope_zero_right)
      ((h2.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.mul_const (-(2*atZero m)/100))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))] with q hq hu
    change 0 < q at hq
    rw [smul_eq_mul,hg,sub_zero,add_comm 2 q,← div_eq_inv_mul,← mul_div_assoc,gap_formula hm he hq,
      mul_right_comm,mul_div_cancel_right₀ _ hq.ne']
    exact mul_le_mul_of_nonneg_left (score_small he hm hq (le_of_lt hu)) (factor_pos hq).le
  norm_num [factor,r] at hh
  field_simp
  linarith only [hh]

end EK.Lattice
