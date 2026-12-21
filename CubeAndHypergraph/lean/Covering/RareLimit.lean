import Covering.RarePrice

/-! Uniform high-demand asymptotics and the one-hit specialization. -/
open Real Filter Topology
noncomputable section
namespace Cube.Rare
open Compress
variable {q n d l t r : ℕ}

lemma scale_ratio (hr : 64 ≤ r) {Y : ℝ} (hw : (r:ℝ)*Y ≤ t) :
    (1+18*err r)*((t:ℝ)+Y) ≤ (1+20*err r)*t := by
  have he := err_pos hr
  have he' := err_low hr
  have h : Y ≤ err r*t := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    rw [err,one_div,inv_mul_eq_div,le_div_iff₀ hr',mul_comm _ (r:ℝ)]
    exact hw
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
    (by positivity : (0:ℝ) ≤ 1+18*err r)).trans
  rw [← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [he,mul_le_mul_of_nonneg_left he' he.le])
    (Nat.cast_nonneg _)

theorem ratio (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : beginAt r ≤ d) (ht : 0 < t) (hu : t ≤ number q d l)
    (hw : (r:ℝ)*constant r*threshold q d l ≤ t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+20*err r := by
  rw [mul_assoc] at hw
  exact Uniform.relative_of_fee hq hl hn ht hu
    ((every_demand hr hq hl hn hd ht hu).trans (scale_ratio hr hw))

lemma one_le (hl : l < d) (hd : 4 ≤ d) (q : ℕ) :
    1 ≤ threshold q d l := by
  have h4 : (2:ℝ)^2 ≤ d := by exact_mod_cast hd
  have hx := log_le_log (by norm_num) h4
  rw [log_pow] at hx
  norm_num at hx
  have h : 1 ≤ log d := by linarith only [hx,log_two_gt_d9]
  unfold threshold
  split
  · unfold base
    exact le_add_of_nonneg_of_le (by positivity) (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ d by omega)) h)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d-l by omega)) h

theorem one (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n) (hd : beginAt 64 ≤ d) :
    fee q n d l 1 ≤ 2*(1+(constant 64:ℝ))*threshold q d l := by
  haveI : NeZero q := ⟨by omega⟩
  have hw := one_le hl (show 4 ≤ d by unfold beginAt at hd; omega) q
  apply (every_demand (by decide) hq hl hn hd (by decide : 0 < 1) (number_pos hl.le)).trans
  rw [Nat.cast_one,mul_assoc,add_mul 1 (constant 64:ℝ),one_mul]
  apply mul_le_mul _ (add_le_add hw le_rfl) _ (by norm_num)
  · norm_num [err]
  have hw' := zero_le_one.trans hw
  positivity

theorem uniform_limit (q n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (t i:ℝ) / threshold (q i) (d i) (l i)) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision (half_pos hx)
  filter_upwards [h,hd.eventually_ge_atTop (beginAt r),
    ht.eventually_ge_atTop ((r:ℝ)*constant r)] with i hi hs hw
  obtain ⟨hq,hl,hn,ht',hu⟩ := hi
  rw [le_div_iff₀ (threshold_pos hq hl)] at hw
  obtain ⟨a,b⟩ := ratio hr hq hl hn hs ht' hu hw
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [a,b,hx,he]

end Cube.Rare
