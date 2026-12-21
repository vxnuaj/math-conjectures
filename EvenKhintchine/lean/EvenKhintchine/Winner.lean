import EvenKhintchine.BranchCost

noncomputable section
namespace EK.Transition
open Real Filter Topology Set Finset
variable {m k : ℕ} {p q b B c d : ℝ}

/-- Distance to the winning family alone. At a tie either choice is valid
because the multiplier in the sharp bound vanishes. -/
def winnerCost (q p : ℝ) (a : Fin (m+1) → ℝ) :=
  if p ≤ q then padCost a else cost a (flat (m+1))

def WinnerBound (m : ℕ) (q p t : ℝ) :=
  ∀ a : Fin (m+1) → ℝ, ∑ i, a i ^ 2 = 1 →
    moment a p + (p-2)*(t * winnerCost q p a) ≤ Best m p

theorem winnerCost_nn (q p : ℝ) (a : Fin (m+1) → ℝ) : 0 ≤ winnerCost q p a := by
  unfold winnerCost; split
  · exact padCost_nn _
  · exact cost_nonneg ..

private theorem convert_gap {u v s f g x y z : ℝ}
    (hs : 0 < s) (hu : 0 ≤ u) (hz : 0 ≤ z) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (hc : 2*d ≤ c) (hb : 8*d ≤ b)
    (h : v ≤ max (x-u*(c*f)) (y-u*(c*g)))
    (hfg : s*f ≤ 2*(s*g)+8) (hxy : u*(b*z) ≤ s*(x-y)) :
    v + u*(d*min 1 z*f) ≤ x := by
  have hm := le_min (by norm_num : (0:ℝ) ≤ 1) hz
  have ht : 2*(d*min 1 z) ≤ c := by
    linarith only [hc,mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) z) hd]
  rw [← le_sub_iff_add_le]
  apply h.trans
  refine max_le (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hd hm]) hf) hu)) ?_
  have h' : s*(d*min 1 z*f) ≤ s*(c*g) + b*z := by
    have h0 := mul_nonneg hd hm
    have h1 := mul_le_mul_of_nonneg_left hfg h0
    have h2 := mul_le_mul_of_nonneg_right ht (mul_nonneg hs.le hg)
    have h3 := mul_le_mul_of_nonneg_right hb hz
    have h4 := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) z) hd
    linarith only [h1,h2,h3,h4]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hxy,mul_le_mul_of_nonneg_left h' hu]

theorem winner_from_scale {z : ℝ} (hq : Crossing (lengthE k) q) (hp : p ∈ Ioo (2:ℝ) 3)
    (hs : SplitGap (lengthE k) c p) (h5 : 0 ≤ z)
    (h2 : (p-2)*(b*z) ≤ (lengthO k:ℝ)^2 *
      |moment (flat (lengthO k)) p - moment (flat (lengthE k)) p|)
    (hd : 0 ≤ d) (hc : 2*d ≤ c) (hb : 8*d ≤ b) :
    WinnerBound (lengthE k) q p (d * min 1 z) := by
  intro a ha
  have h := hs a ha
  have h1 := cost_compare (by unfold lengthE;omega) a
  have h3 : 0 < (lengthO k:ℝ)^2 := by unfold lengthO;positivity
  have h4 := sub_nonneg.mpr hp.1.le
  have h6 := cost_nonneg a (flat (lengthE k+1))
  have h7 := padCost_nn a
  unfold winnerCost Best
  unfold lengthO at h2 h3
  split
  · next hle =>
      have h8 : moment (flat (lengthE k + 1)) p ≤ moment (flat (lengthE k)) p := by
        rcases lt_or_eq_of_le hle with hlt|rfl
        · exact (hq.below p hp.1 hlt).le
        · exact hq.tie.le
      rw [max_eq_right h8]
      rw [max_comm] at h
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h8)] at h2
      exact convert_gap h3 h4 h5 h7 h6 hd hc hb h h1.2 h2
  · next hlt =>
      have h8 := (hq.above p (lt_of_not_ge hlt) hp.2).le
      rw [max_eq_left h8]
      rw [abs_of_nonneg (sub_nonneg.mpr h8)] at h2
      exact convert_gap h3 h4 h5 h6 h7 hd hc hb h h1.1 h2

theorem winner_from_split (hq : Crossing (lengthE k) q) (hp : p ∈ Ioo (2:ℝ) 3)
    (hs : SplitGap (lengthE k) c p) (ht : separatedBy k q b B)
    (hd : 0 ≤ d) (hc : 2*d ≤ c) (hb : 8*d ≤ b) :
    WinnerBound (lengthE k) q p (d * min 1 (phaseDistance k q p)) :=
  winner_from_scale hq hp hs (phaseDistance_nn ..) (ht p hp).1 hd hc hb

theorem winner_necessary (hq : Crossing (lengthE k) q) (hp : p ∈ Ioo (2:ℝ) 3)
    (h : WinnerBound (lengthE k) q p c) (ht : separatedBy k q b B)
    (h1 : phaseDistance k q p ≤ 1) :
    c ≤ B * phaseDistance k q p := by
  have hh := (ht p hp).2 h1
  have hm : 0 < lengthE k := by unfold lengthE;omega
  have he : 0 < p-2 := sub_pos.mpr hp.1
  have hs := sq_nonneg (lengthO k:ℝ)
  have hlow : (p-2)*c ≤ (lengthO k:ℝ)^2 *
      |moment (flat (lengthO k)) p - moment (flat (lengthE k)) p| := by
    rcases le_total c 0 with hc|hc
    · exact (mul_nonpos_of_nonneg_of_nonpos he.le hc).trans (by positivity)
    have ht' := mul_nonneg he.le hc
    by_cases hl : p ≤ q
    · have h2 := h (flat (lengthO k)) (flat_unit (by omega))
      rw [winnerCost,if_pos hl,Best] at h2
      have hu : moment (flat (lengthE k + 1)) p ≤ moment (flat (lengthE k)) p := by
        rcases lt_or_eq_of_le hl with hlt|rfl
        · exact (hq.below p hp.1 hlt).le
        · exact hq.tie.le
      rw [max_eq_right hu] at h2
      dsimp only [lengthO] at h2 hs ⊢
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith only [mul_le_mul_of_nonneg_left h2 hs,
        mul_le_mul_of_nonneg_left (padCost_range hm).1 ht']
    · let j : Fin (lengthE k+1) := 0
      have h2 := h (pad j) (pad_unit hm j)
      have hu := (hq.above p (lt_of_not_ge hl) hp.2).le
      rw [winnerCost,if_neg hl,pad_value,Best,max_eq_left hu] at h2
      unfold lengthO at hs ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith only [mul_le_mul_of_nonneg_left h2 hs,
        mul_le_mul_of_nonneg_left (pad_range hm j).1 ht']
  exact le_of_mul_le_mul_left (hlow.trans hh) he

theorem winner_stability :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ᶠ k in atTop,
      ∀ q, Crossing (lengthE k) q → ∀ p ∈ Ioo (2:ℝ) 3,
        WinnerBound (lengthE k) q p (d * min 1 (phaseDistance k q p)) ∧
        (phaseDistance k q p ≤ 1 → ∀ c, WinnerBound (lengthE k) q p c →
          c ≤ B * phaseDistance k q p) := by
  obtain ⟨c,hc,hc'⟩ := split_gap
  obtain ⟨b,B,hb,hB,h⟩ := phase_separation
  let d := min (c/2) (b/8)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨d,B,hd,hB,?_⟩
  filter_upwards [hc',h] with k hk hs q hq p hp
  exact ⟨winner_from_split hq hp (hk p hp.1 hp.2) (hs q hq) hd.le
    (by unfold d;linarith [min_le_left (c/2) (b/8)])
    (by unfold d;linarith [min_le_right (c/2) (b/8)]),
    fun h1 _ hw => winner_necessary hq hp hw (hs q hq) h1⟩

theorem entropy_pad :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k in atTop,
      ∀ a : Fin (lengthO k) → ℝ, ∑ i, a i ^ 2 = 1 →
        entropy a + d * padCost a ≤ entropy (flat (lengthE k)) := by
  obtain ⟨d,_,hd,_,h⟩ := winner_stability
  obtain ⟨q,hq,_,h'⟩ := phase_transition
  refine ⟨d,hd,?_⟩
  filter_upwards [h,h',hq.eventually_const_le (show (5:ℝ)/2 < 3 by norm_num),
    level_top.eventually (eventually_ge_atTop 4)] with k hk hf hq' hl a ha
  have hc : Crossing (lengthE k) (q k) := hf.1
  have hm : 0 < lengthE k := by unfold lengthE;omega
  have hd' := (deriv_moment a).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const (d*padCost a))
  rw [one_mul] at hd'
  apply le_of_tendsto_of_tendsto hd'.tendsto_slope_zero_right
    (deriv_moment (flat (lengthE k))).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1/4 at hu
  have htq : 2+t < q k := by linarith
  have hwin : 1 ≤ phaseDistance k (q k) (2+t) := by
    rw [phaseDistance,abs_of_nonpos (sub_nonpos.mpr htq.le)]
    nlinarith
  have hw := (hk _ hc (2+t) ⟨by linarith,by linarith⟩).1 a ha
  rw [min_eq_left hwin,mul_one,winnerCost,if_pos htq.le,Best,
    max_eq_right (hc.below _ (by linarith) htq).le] at hw
  simp only [smul_eq_mul, Pi.add_apply, sub_self, zero_mul, add_zero, second, ha, flat_unit hm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub hw le_rfl) (by positivity)

end EK.Transition
