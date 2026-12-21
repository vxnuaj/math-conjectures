import Covering.Sharp

/-! No dependence on the ambient dimension or covering dimension is
hidden in the choice of threshold. -/
open Real Filter Topology
noncomputable section
namespace Cube
variable {q n d l t r : ℕ}

def threshold (r q : ℕ) := scale r q^9 + 2^reserve q (start r q) + 1

lemma threshold_pos (r q : ℕ) : 0 < threshold r q := Nat.succ_pos _

lemma threshold_dim (hd : 0 < d) (ht : threshold r q*d^2 ≤ t) (hu : t ≤ number q d l) :
    start r q ≤ d := by
  have ha : threshold r q ≤ 2^reserve q d :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos hd)).trans (ht.trans (hu.trans (number_le ..)))
  by_contra! h
  have hb : 2^reserve q d ≤ 2^reserve q (start r q) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h.le)
  unfold threshold at ha
  omega

lemma precision {x : ℝ} (hx : 0 < x) : ∃ r : ℕ, 64 ≤ r ∧ 11*err r < x := by
  obtain ⟨r,hr⟩ := exists_nat_gt (11/x)
  refine ⟨r+64,by omega,?_⟩
  rw [err,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hx] at hr
  push_cast; linarith

variable [NeZero q]

lemma threshold_upper (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (ht : threshold r q*d^2 ≤ t) (hu : t ≤ number q d l) :
    density q n d l t ≤ (1+11*err r)*frac q d l t := by
  apply (density_bound hn hl.le hu).mpr
  exact finite_sharp hr hq hl hn (threshold_dim (by omega) ht hu)
    ((Nat.mul_le_mul_right _ (show scale r q^9 ≤ threshold r q from (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans ht)
    hu

theorem uniform_sharp (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    ∃ T : ℕ, 0 < T ∧ ∀ n d l t : ℕ, l < d → d ≤ n → T*d^2 ≤ t → t ≤ number q d l →
      1 ≤ quotient q n d l t ∧ quotient q n d l t < 1+x := by
  obtain ⟨r,hr,he⟩ := precision hx
  refine ⟨threshold r q,threshold_pos ..,fun n d l t hl hn ht hu => ?_⟩
  have hh : scale r q^9*d^2 ≤ t :=
    (Nat.mul_le_mul_right _ (show scale r q^9 ≤ threshold r q from (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans ht
  obtain ⟨h,h'⟩ := ratio_finite hr hq hl hn (threshold_dim (by omega) ht hu) hh hu
  exact ⟨h,by linarith⟩

theorem sharp_limit (hq : 2 ≤ q) (n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, l i < d i ∧ d i ≤ n i ∧ 0 < t i ∧ t i ≤ number q (d i) (l i))
    (ht : Tendsto (fun i => (t i:ℝ)/(d i:ℝ)^2) atTop atTop) :
    Tendsto (fun i => quotient q (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro x hx
  obtain ⟨T,_,hh⟩ := uniform_sharp hq hx
  filter_upwards [h,ht.eventually_ge_atTop (T:ℝ)] with i hi hm
  obtain ⟨hl,hn,_,hu⟩ := hi
  have hd : 0 < d i := by omega
  rw [le_div_iff₀ (by positivity)] at hm
  obtain ⟨h1,h2⟩ := hh _ _ _ _ hl hn (by exact_mod_cast hm) hu
  rw [Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ quotient q (n i) (d i) (l i) (t i) - 1)]
  linarith

theorem all_cube (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n d l t : ℕ, l < d → d ≤ n → 1 ≤ t → t ≤ number q d l →
    (t:ℝ)/number q d l ≤ density q n d l t ∧
      density q n d l t ≤ C*((t:ℝ)+(d:ℝ)^2)/number q d l := by
  let T := threshold 64 q
  have hT : 0 < T := threshold_pos ..
  refine ⟨2*T,by positivity,?_⟩
  intro n d l t hl hn ht hu
  have hN : (0:ℝ) < number q d l := Nat.cast_pos.mpr (number_pos hl.le)
  refine ⟨density_ge hn hl.le hu,?_⟩
  let s := max t (T*d^2)
  have hs : (s:ℝ) ≤ T*((t:ℝ)+(d:ℝ)^2) := by
    have hh : s ≤ T*(t+d^2) := by
      rw [mul_add]
      exact max_le ((Nat.le_mul_of_pos_left _ hT).trans (Nat.le_add_right ..))
        (Nat.le_add_left ..)
    exact_mod_cast hh
  apply (density_bound hn hl.le hu).mpr
  by_cases hc : s ≤ number q d l
  · have he := threshold_upper (by decide : 64 ≤ 64) hq hl hn
      (show threshold 64 q*d^2 ≤ s from le_max_right ..) hc
    apply ((density_bound hn hl.le hc).mp he).mono (le_max_left ..)
    rw [frac,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    have hh : 1+11*err 64 ≤ 2 := by norm_num [err]
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  apply (full _ hu).mono le_rfl
  rw [le_div_iff₀ hN]
  linarith [show (number q d l:ℝ) < s by exact_mod_cast lt_of_not_ge hc]

end Cube
