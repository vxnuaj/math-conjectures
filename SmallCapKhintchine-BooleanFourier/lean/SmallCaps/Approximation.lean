import SmallCaps.Hybrid
import SmallCaps.Branches

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology
variable {m : ℕ} {t θ : ℝ}

def profile (m : ℕ) (t : ℝ) := t*corr m t + R m t

theorem profile_limit (m : ℕ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n => moment (hybrid m n z 1)) atTop (𝓝 (profile m z)) := by
  have h := hybrid_limit m z 1
  simp only [normal_mix hz.le zero_lt_one,E_add,E_mul,div_one] at h
  simpa only [one_mul,profile,corr,R] using h

theorem profile_deriv (m : ℕ) (z : ℝ) : HasDerivAt (profile m) (corr m z) z := by
  have h := ((hasDerivAt_id' z).fun_mul (corr_deriv m z)).fun_add (R_deriv m z)
  convert h using 1 <;> try rfl
  ring

theorem slope_bound (m n : ℕ) (t h : ℝ) :
    h * active m n t ≤ moment (hybrid m n (t+h) 1) - moment (hybrid m n t 1) := by
  have he := support_le (hybrid m n (t+h) 1)
    (show bounded (threshold m n t) from fun x => (threshold_bool m n t x).le)
  rw [← support_identity,threshold_test] at he
  rw [threshold_exact m n t]
  linarith

theorem active_limit (m : ℕ) (ht : 0 < t) :
    Tendsto (fun n => active m n t) atTop (𝓝 (corr m t)) := by
  have hd := profile_deriv m t
  have hl : ∀ h, 0 < t+h → Tendsto
      (fun n => h⁻¹ * (moment (hybrid m n (t+h) 1) - moment (hybrid m n t 1)))
      atTop (𝓝 (h⁻¹ • (profile m (t+h) - profile m t))) :=
    fun h hp => ((profile_limit m hp).sub (profile_limit m ht)).const_mul _
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hp : ∀ᶠ h : ℝ in 𝓝[<] 0, 0 < t+h := by
      have h : ∀ᶠ y : ℝ in 𝓝 0, -t < y := lt_mem_nhds (by linarith)
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
      linarith
    have hn : ∀ᶠ h : ℝ in 𝓝[<] 0, h < 0 := self_mem_nhdsWithin
    obtain ⟨h,hh,hp',h'⟩ := (hn.and (hp.and (hd.tendsto_slope_zero_left.eventually_const_lt hb))).exists
    filter_upwards [(hl h hp').eventually_const_lt h'] with n he
    apply he.trans_le
    rw [inv_mul_eq_div,div_le_iff_of_neg hh,mul_comm _ h]
    exact slope_bound m n t h
  · intro b hb
    have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,h'⟩ := (hn.and (hd.tendsto_slope_zero_right.eventually_lt_const hb)).exists
    filter_upwards [(hl h (add_pos ht hh)).eventually_lt_const h'] with n he
    apply lt_of_le_of_lt _ he
    rw [le_inv_mul_iff₀ hh]
    exact slope_bound m n t h

theorem residual_limit (m : ℕ) (ht : 0 < t) :
    Tendsto (fun n => residual m n t) atTop (𝓝 (R m t)) := by
  have h := (profile_limit m ht).sub ((active_limit m ht).const_mul t)
  simpa only [threshold_exact,profile,add_sub_cancel_left] using h

def score (m : ℕ) (t : ℝ) := m * (corr m t / m)^2 + R m t ^ 2

theorem score_continuous (m : ℕ) : Continuous (score m) := by
  have hr : Continuous (R m) := continuous_iff_continuousAt.mpr (fun t => (R_deriv m t).continuousAt)
  exact (continuous_const.mul (((corr_continuous m).div_const _).pow 2)).add (hr.pow 2)

theorem threshold_limit (hm : 0 < m) (ht : 0 < t) :
    Tendsto (fun n => W (threshold m n t)) atTop (𝓝 (score m t)) := by
  have h := ((((active_limit m ht).div_const (m:ℝ)).pow 2).const_mul (m:ℝ)).add
    ((residual_limit m ht).pow 2)
  exact h.congr' ((eventually_gt_atTop (0:ℕ)).mono fun _ hn => (threshold_weight hm hn t).symm)

theorem threshold_cap (ho : Odd m) (ht : 0 < t) (hc : corr m t < m*θ) :
    ∀ᶠ n in atTop, cap (coeff (threshold m n t)) θ := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have h0 := corr_increasing ho ht
  rw [corr_zero] at h0
  have hcap : |corr m t / m| < θ := by
    rw [abs_of_pos (div_pos h0 hm), div_lt_iff₀ hm,mul_comm]
    exact hc
  have hθ := (abs_nonneg _).trans_lt hcap
  have h1 := ((active_limit m ht).div_const (m:ℝ)).abs.eventually_lt_const hcap
  have h2 := ((residual_limit m ht).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).abs
  rw [abs_zero] at h2
  filter_upwards [h1,h2.eventually_lt_const hθ,eventually_gt_atTop (0:ℕ)] with n hn hn' hp
  intro i
  induction i using Fin.addCases with
  | left i => rw [active_eq ho.pos]; exact hn.le
  | right i => rw [residual_eq hp]; exact hn'.le

theorem lower_F (ho : Odd m) (ht : slope m θ t) {v : ℝ} (hv : v < J m θ t) :
    ∃ w ∈ Fset θ, v < w := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have he : score m t = J m θ t := by
    unfold score J
    rw [ht.2,mul_comm (m:ℝ) θ,mul_div_cancel_right₀ _ hp.ne']
  have hs : Tendsto (score m) (𝓝[<] t) (𝓝 (J m θ t)) :=
    he ▸ (score_continuous m).continuousWithinAt
  have h1 : ∀ᶠ x : ℝ in 𝓝[<] t, x < t := self_mem_nhdsWithin
  have h2 : ∀ᶠ x : ℝ in 𝓝[<] t, 0 < x := (lt_mem_nhds ht.1 : ∀ᶠ x in 𝓝 t, 0 < x).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hp',h⟩ := (h1.and (h2.and (hs.eventually_const_lt hv))).exists
  obtain ⟨n,hn,hv'⟩ := ((threshold_cap ho hp' ((corr_increasing ho hx).trans_eq ht.2)).and
    ((threshold_limit ho.pos hp').eventually_const_lt h)).exists
  exact ⟨_,⟨_,_,threshold_bool m n x,hn,rfl⟩,hv'⟩

theorem lower_K (ho : Odd m) {b v : ℝ} (hb : Kinterval m b) (hv : v < G m b) :
    ∃ w ∈ Kset b, v < w := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  have hb1 : (m:ℝ)*b^2 < 1 := by
    have hh := (lt_div_iff₀ (sqrt_pos_of_pos hm)).mp hb.2
    have hs := (sq_lt_sq₀ (by positivity : 0 ≤ b * √(m:ℝ)) zero_le_one).mpr hh
    rw [mul_pow,sq_sqrt hm.le,one_pow,mul_comm] at hs
    exact hs
  obtain ⟨n,hn,he⟩ := ((hybrid_feasible hbp hb1).and
    ((hybrid_limit m b (√(1-m*b^2))).eventually_const_lt hv)).exists
  exact ⟨_,⟨_,_,hn,rfl⟩,he⟩
end SmallCaps
