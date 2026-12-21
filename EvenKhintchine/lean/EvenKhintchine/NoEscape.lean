import EvenKhintchine.Concentrate

noncomputable section
namespace EK.Transition
open Real Set Filter Topology

def firstMass (p : ℝ) := area * (Minor.wt p (center 0) * (1*((center 0)^2/2)))

theorem firstMass_pos (p : ℝ) : 0 < firstMass p := by
  have h : 0 < center 0 := by linarith [center_ge 0]
  have ht := area_pos
  unfold firstMass Minor.wt
  positivity

theorem firstMass_three : 2*A 3 < 7/4*firstMass 3 := by
  rw [firstMass,wt_three _ (by linarith [center_ge 0]),A3]
  have hh : center 0 = π := by norm_num [center]
  rw [hh]
  have ha := area_pos
  have hc : π^2 < 21/2 := by nlinarith [pi_lt_d2,pi_pos]
  field_simp
  nlinarith

namespace Failures
variable (s : Failures)

theorem no_full {b : ℝ} (hb : 1 ≤ b) (hu : b ≤ 2)
    (hl : Tendsto s.lam s.L (𝓝 b)) (hw : Tendsto (fun i => (s.X i).w) s.L (𝓝 0)) :
    False := by
  have hp := rate_finite s.long_n hb hl
  have ht := A_limit s.closed hp (by norm_num)
  have h0 : ∀ᶠ i in s.L, 0 < (s.X i).w := Eventually.of_forall fun i => (s.beats i).full_pos
  have hq : Tendsto (fun i => (s.X i).C/(s.X i).w) s.L (𝓝 4) := by
    have hh := (hw.sqrt.const_mul 4).add hw
    rw [sqrt_zero,mul_zero,zero_add] at hh
    refine by_error tendsto_const_nhds (negligible ?_ hh)
    filter_upwards [h0] with i hi
    rw [div_sub' hi.ne',abs_div,abs_of_pos hi,div_le_iff₀ hi,mul_comm _ (4:ℝ)]
    exact (s.x i).full_C_near
  have hc := by_error (hq.mul ht) (relative_H s.long_n s.closed hw h0)
  have hT := full_tail_limit s.long_n s.odd s.closed hp h0 hw
  have hh := hc.add (hl.mul hT)
  have he : 4*A 3 + b*(-A 3) ≤ 0 := by
    apply le_of_tendsto_of_tendsto hh (show Tendsto (fun i => 20*s.c i) s.L (𝓝 0) from
      by simpa using s.small.const_mul 20)
    filter_upwards [h0,hw.eventually_le_const zero_lt_one] with i hi hi'
    have h : (s.X i).raw (s.p i) < s.c i*(s.x i).F := (s.beats i).raw_full
    have hf : (s.x i).F ≤ 20*(s.X i).w := (s.x i).F_near hi'
    change (s.X i).H (s.p i)/(s.X i).w + rate (s.m i+1) (s.p i) *
      ((s.X i).tail 0 (s.p i)/(s.X i).w) ≤ 20*s.c i
    rw [← mul_div_assoc,← add_div,div_le_iff₀ hi]
    exact le_trans h.le (by
      linarith only [mul_le_mul_of_nonneg_left hf (s.beats i).pos.le])
  nlinarith [A_pos (show (3:ℝ) ∈ Icc (2:ℝ) 3 by norm_num)]

namespace Limits
variable {s} (t : s.Limits)

theorem no_pad (j : ∀ i, Fin (s.m i+1))
    (hw : Tendsto (fun i => ((s.x i).near (j i)).w) s.L (𝓝 0))
    {b : ℝ} (hl : ∀ᶠ i in s.L, b ≤ s.lamE i) (hb : 2*A t.r < b*firstMass t.r) : False := by
  let a := fun i => (s.x i).near (j i)
  have h0 : ∀ᶠ i in s.L, 0 < (a i).w :=
    Eventually.of_forall fun i => (s.beats i).near_pos (s.pos i) (j i)
  have hA := A_limit s.closed t.pt t.range
  have hH := relative_H s.long s.closed hw h0
  have hT : Tendsto (fun i => (a i).piece 0 (s.p i)/(a i).w) s.L (𝓝 (firstMass t.r)) :=
    piece_limit s.long s.closed t.pt h0 hw (s.even.mono fun i hi => phase_even hi 0)
  have hr := hT.sub ((tendsto_natCast_atTop_atTop.comp s.long).const_div_atTop allowance)
  rw [sub_zero] at hr
  have hh := ((hH.sub (hA.const_mul 2)).add (hr.const_mul b))
  have hhi := pad_tail_lower s.long s.even s.closed h0 hw
  have ht : 0-2*A t.r+b*firstMass t.r ≤ 0 := by
    apply le_of_tendsto_of_tendsto hh (show Tendsto (fun i => 50*s.c i) s.L (𝓝 0) from
      by simpa using s.small.const_mul 50)
    filter_upwards [hl,hhi,h0,hw.eventually_le_const zero_lt_one,
      hr.eventually_const_le (firstMass_pos t.r)] with i hi ht' hi' hw' hp
    have hg : (s.x i).G ≤ 50*(a i).w := (s.x i).G_near (s.pos i) (j i) hw'
    have hc : -2 ≤ (a i).C/(a i).w := (le_div_iff₀ hi').mpr (a i).C_lower
    have hC := mul_le_mul_of_nonneg_right hc (A_pos (s.beats i).closed).le
    have h1 := mul_le_mul hi ht' hp (zero_le_one.trans (rate_bounds (s.pos i)
      (s.beats i).closed).1)
    have h2 : (a i).raw (s.p i) / (a i).w ≤ 50*s.c i := by
      rw [div_le_iff₀ hi']
      exact ((s.beats i).raw_near (s.pos i) (j i)).le.trans (by
        linarith only [mul_le_mul_of_nonneg_left hg (s.beats i).pos.le])
    rw [Pattern.raw,add_div,mul_div_assoc] at h2
    change b*((a i).piece 0 (s.p i)/(a i).w - allowance/(s.m i:ℝ)) ≤
      rate (s.m i) (s.p i)*((a i).tail 0 (s.p i)/(a i).w) at h1
    change (a i).H (s.p i)/(a i).w-(a i).C/(a i).w*A (s.p i)-2*A (s.p i)+
      b*((a i).piece 0 (s.p i)/(a i).w - allowance/(s.m i:ℝ)) ≤ 50*s.c i
    linarith only [h1,h2,hC]
  linarith

include t in
theorem impossible : False := by
  have hd : Tendsto (fun i => s.lamE i - s.lam i) s.L (𝓝 0) :=
    rate_difference s.long s.closed
  rcases ultra_top s.U (Eventually.of_forall s.lam_one) with ⟨b,hb,ht⟩|ht
  · obtain ⟨h3,h1,h2⟩ := t.finite hb ht
    have hh : t.D + t.W ≤ 1 := by
      rcases le_total b 2 with h|h
      · nlinarith [t.dpos,mul_le_mul_of_nonneg_right h t.dpos]
      · nlinarith [t.wpos,mul_le_mul_of_nonneg_right h t.wpos]
    rcases t.near_cases hh with ⟨hw,hW⟩|⟨hD,j,hj⟩
    · exact s.no_full hb (by nlinarith [t.dpos]) ht hw
    have h' : Tendsto s.lamE s.L (𝓝 b) := by_error ht hd
    have hl : 7/4 < b := by nlinarith [t.wpos]
    exact t.no_pad j hj (h'.eventually_const_le hl) (by rw [h3];exact firstMass_three)
  have h0 := t.infinite ht
  rcases t.near_cases (by linarith [t.D_le]) with ⟨_,hh⟩|⟨_,j,hj⟩
  · linarith
  let b := (2*A t.r+1)/firstMass t.r
  have hl : ∀ᶠ i in s.L, b ≤ s.lamE i := by
    filter_upwards [ht.eventually (eventually_ge_atTop (b+1)),hd.eventually_const_le
      (show (-1:ℝ)<0 by norm_num)] with i hi hi'
    linarith only [hi,hi']
  apply t.no_pad j hj hl
  unfold b
  rw [div_mul_cancel₀ _ (firstMass_pos _).ne']
  linarith
end Limits

include s in
theorem impossible : False := by
  obtain ⟨t⟩ := s.limits
  exact t.impossible
end Failures
end EK.Transition
