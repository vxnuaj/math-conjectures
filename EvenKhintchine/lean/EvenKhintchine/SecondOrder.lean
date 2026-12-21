import EvenKhintchine.ProfileRate
import EvenKhintchine.Transversality

/-! Second order of the odd crossing, and an implicit equation with
an error smaller than any fixed negative power of the logarithm. -/
noncomputable section
namespace EK.Transition
open Real Filter Topology Set
variable {p q : ℕ → ℝ}

theorem ratio_profile (d : ℝ) (hp : ∀ᶠ k in atTop, p k ∈ Icc (2:ℝ) 3) :
    Tendsto (fun k => level k ^ d * (ratio k (p k) - profile (p k))) atTop (𝓝 0) := by
  have hl : Tendsto (fun k => level k ^ d / √(lengthO k)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop d (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,sqrt_eq_rpow] using!
      h.comp (tendsto_natCast_atTop_atTop.comp lengthO_top)
  refine negligible (g:=fun k => (level k ^ d / √(lengthO k))*ratioConst) ?_
    (by simpa using hl.mul_const ratioConst)
  filter_upwards [eventually_accurate,hp] with k hk h
  have h0 := (rpow_pos_of_pos (level_pos k) d).le
  rw [abs_mul,abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left (hk.error h) h0).trans_eq (by ring)

theorem crossing_limits (h : ∀ᶠ k in atTop, Crossing (2*k+2) (q k)) :
    Tendsto q atTop (𝓝 3) ∧
    Tendsto (fun k => (3-q k)*level k) atTop (𝓝 (2*log 2)) ∧
    ∀ᶠ k in atTop, (3-q k)*level k = 2*ratio k (q k) := by
  obtain ⟨r,hr,hl,he⟩ := phase_transition
  have hh : r =ᶠ[atTop] q := by
    filter_upwards [h,he] with k hq h1
    exact (hq.unique h1.1.inside.1 h1.1.inside.2).mp h1.1.tie
  refine ⟨hr.congr' hh,hl.congr' ?_,?_⟩
  · filter_upwards [hh] with k hk
    rw [hk,level]
  filter_upwards [hh,he] with k hk he
  rw [← hk]
  exact he.2.2

theorem crossing_equation (h : ∀ᶠ k in atTop, Crossing (2*k+2) (q k)) (d : ℝ) :
    Tendsto (fun k => level k ^ d * ((3-q k)*level k - 2*profile (q k))) atTop (𝓝 0) := by
  have he := (crossing_limits h).2.2
  have hr := ratio_profile d (p:=q) (h.mono fun _ hk => Ioo_subset_Icc_self hk.inside)
  have h1 := hr.const_mul 2
  rw [mul_zero] at h1
  apply h1.congr'
  filter_upwards [he] with k hk
  rw [hk];ring

/-- The second coefficient in 3-q is strictly negative. -/
theorem second_order (h : ∀ᶠ k in atTop, Crossing (2*k+2) (q k)) :
    Tendsto (fun k => ((3-q k)*level k - 2*log 2)*level k) atTop
      (𝓝 (-4*log 2*crossSlope)) := by
  obtain ⟨hq,hl,-⟩ := crossing_limits h
  have ht : Tendsto q atTop (𝓝[<] 3) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq,h.mono fun _ hk => hk.inside.2⟩
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp) |>.mp profile_deriv).comp ht
  have hh := (crossing_equation h 1).sub ((hl.mul hs).const_mul 2)
  rw [show 0-2*(2*log 2*crossSlope) = -4*log 2*crossSlope by ring] at hh
  apply hh.congr'
  filter_upwards [h] with k hk
  simp only [rpow_one,Function.comp_apply,slope_def_field,profile_three]
  have hn := sub_ne_zero.mpr hk.inside.2.ne
  field_simp
  ring

theorem second_order_crossing :
    ∃ q : ℕ → ℝ, (∀ᶠ k in atTop, Crossing (2*k+2) (q k)) ∧
      Tendsto (fun k => ((3-q k)*level k - 2*log 2)*level k) atTop (𝓝 (-4*log 2*crossSlope)) ∧
      (∀ᶠ k in atTop, 3-2*log 2/level k < q k) := by
  obtain ⟨q,_,_,he⟩ := phase_transition
  have h := he.mono fun _ hk => hk.1
  have ht := second_order h
  refine ⟨q,h,ht,?_⟩
  have hs := (log_pos (by linarith [pi_gt_three] : 1 < π)).trans crossSlope_lower
  have hh : -4*log 2*crossSlope < 0 := by
    have := log_pos (by norm_num : (1:ℝ)<2)
    exact mul_neg_of_neg_of_pos (by linarith) hs
  filter_upwards [ht.eventually (gt_mem_nhds hh)] with k hk
  have hl := level_pos k
  have h1 : (3-q k)*level k - 2*log 2 < 0 := neg_of_mul_neg_left hk hl.le
  rw [sub_lt_comm,lt_div_iff₀ hl]
  linarith
end EK.Transition
