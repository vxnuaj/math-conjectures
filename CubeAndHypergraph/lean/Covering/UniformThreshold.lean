import Covering.AllLetters

/-! A single threshold across every alphabet and both types of
covering dimension. All constants are independent of q and n. -/
noncomputable section
open Finset Real Filter Topology
namespace Cube.Uniform
open Compress
variable {q n d l r t : ℕ}

def threshold (d l : ℕ) : ℝ :=
  if l ≤ 1 then (d:ℝ)^2 else ((d-l:ℕ):ℝ)*log d

def constant (r : ℕ) := max (416*r) (max (scale r (alphabet r)^9) (2*r^2))

def beginAt (r : ℕ) := max (fromDim r) (startDim r)

lemma threshold_pos (hl : l < d) : 0 < threshold d l := by
  have h : 0 < d := by omega
  rw [threshold]
  split
  · positivity
  exact mul_pos (Nat.cast_pos.mpr (by omega))
    (log_pos (by exact_mod_cast (show 1 < d by omega)))

lemma addend_le (r q : ℕ) : addend r q ≤ constant r := by
  unfold constant addend
  split
  next h =>
    exact le_max_of_le_right (le_max_of_le_left
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.le) _))
  exact le_max_of_le_right (le_max_right ..)

lemma roots (hr : 64 ≤ r) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√x+√y)^2 ≤ (1+err r)*(x+r*y) := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [err]
  field_simp
  nlinarith only [sq_nonneg (√x-(r:ℝ)*√y),sq_sqrt hx,sq_sqrt hy,
    congrArg (fun a => (r:ℝ)*a) (sq_sqrt hx),congrArg (fun a => (r:ℝ)*a) (sq_sqrt hy),
    congrArg (fun a => (r:ℝ)^2*a) (sq_sqrt hy)]

theorem every_demand (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : beginAt r ≤ d) (ht : 0 < t) (hu : t ≤ number q d l) :
    fee q n d l t ≤ (1+16*err r)*((t:ℝ)+constant r*threshold d l) := by
  have he := err_pos hr
  have he' := err_low hr
  obtain ⟨hs,hc⟩ := max_le_iff.mp hd
  by_cases h : l ≤ 1
  · apply (low_stars hr hq h hn hs ht hu).trans
    rw [threshold,if_pos h]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (addend_le ..))
        (by positivity))) (by positivity)
  have hp := threshold_pos hl
  have ha := Code.uniform_price hr hq (by omega) hl hn hc ht hu
  rw [threshold,if_neg h] at hp ⊢
  set W := ((d-l:ℕ):ℝ)*log d
  rw [mul_assoc 416] at ha
  apply ha.trans
  apply (mul_le_mul_of_nonneg_left
    (roots hr (Nat.cast_nonneg t) (by positivity : 0 ≤ 416*W)) (by positivity)).trans
  have hh : (416:ℝ)*r ≤ constant r := by
    exact_mod_cast (show 416*r ≤ constant r from le_max_left ..)
  rw [← mul_assoc,mul_left_comm (r:ℝ) 416,← mul_assoc 416]
  exact mul_le_mul (by nlinarith)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hp.le)) (by positivity) (by positivity)

lemma scale_ratio (hr : 64 ≤ r) {Y : ℝ} (hw : (r:ℝ)*Y ≤ t) :
    (1+16*err r)*((t:ℝ)+Y) ≤ (1+18*err r)*t := by
  have he := err_pos hr
  have he' := err_low hr
  have h : Y ≤ err r*t := by
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
    rw [err,one_div,inv_mul_eq_div,le_div_iff₀ hr',mul_comm _ (r:ℝ)]
    exact hw
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl h)
    (by positivity : (0:ℝ) ≤ 1+16*err r)).trans
  rw [← one_add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [he,mul_le_mul_of_nonneg_left he' he.le]) (Nat.cast_nonneg _)

lemma scalar {x y v : ℝ} (hp : 0 < x) (h : x ≤ y) (h' : y ≤ v*x) :
    1 ≤ y/x ∧ y/x ≤ v := by
  rw [le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  exact ⟨h,h'⟩

lemma relative_of_fee (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q d l) {v : ℝ}
    (h : fee q n d l t ≤ v*t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ v := by
  haveI : NeZero q := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hq).ne'⟩
  have hp := frac_pos (q:=q) hl.le ht
  have low : frac q d l t ≤ density q n d l t := density_ge hn hl.le hu
  have high : density q n d l t ≤ v*frac q d l t :=
    (fee_le (q:=q) (n:=n) (t:=t) hl.le (p:=v)).mp h
  exact scalar hp low high

theorem ratio (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : beginAt r ≤ d) (ht : 0 < t) (hu : t ≤ number q d l)
    (hw : (r:ℝ)*constant r*threshold d l ≤ t) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+18*err r := by
  have H := every_demand hr hq hl hn hd ht hu
  have G := scale_ratio (t:=t) (Y:=(constant r:ℝ)*threshold d l) hr
    ((mul_assoc (r:ℝ) (constant r:ℝ) (threshold d l)).symm.le.trans hw)
  exact relative_of_fee hq hl hn ht hu (H.trans G)

theorem one (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n) (hd : beginAt 64 ≤ d) :
    fee q n d l 1 ≤ 2*(1+(constant 64:ℝ))*threshold d l := by
  haveI : NeZero q := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hq).ne'⟩
  have hw : 1 ≤ threshold d l := by
    unfold threshold
    split
    · exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
    have hh : 2^100 ≤ d := le_trans (le_max_left ..)
      (le_trans (le_max_left ..) ((le_max_left ..).trans hd))
    have h4 : (2:ℝ)^2 ≤ d := by exact_mod_cast (show 2^2 ≤ d by omega)
    have hx := log_le_log (by norm_num) h4
    rw [log_pow] at hx
    norm_num at hx
    apply one_le_mul_of_one_le_of_one_le
    · exact_mod_cast (show 1 ≤ d-l by omega)
    linarith only [hx,log_two_gt_d9]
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
    (ht : Tendsto (fun i => (t i:ℝ) / threshold (d i) (l i)) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨r,hr,he⟩ := precision (half_pos hx)
  filter_upwards [h,hd.eventually_ge_atTop (beginAt r),
    ht.eventually_ge_atTop ((r:ℝ)*constant r)] with i hi hs hw
  obtain ⟨hq,hl,hn,ht',hu⟩ := hi
  rw [le_div_iff₀ (threshold_pos hl)] at hw
  obtain ⟨a,b⟩ := ratio hr hq hl hn hs ht' hu hw
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [a,b,hx,he]

end Cube.Uniform
