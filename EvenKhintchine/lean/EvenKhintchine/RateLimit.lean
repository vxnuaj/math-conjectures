import EvenKhintchine.Violation

noncomputable section
namespace EK.Transition
open Real Filter Topology Set
variable {m : ℕ} {p : ℝ}

theorem rate_step (hm : 0 < m) (hp : p ∈ Icc (2:ℝ) 3) :
    |rate m p - rate (m+1) p| ≤ |√m - √(m+1:ℕ)| := by
  have h0 : (1:ℝ) ≤ √m := one_le_sqrt.mpr (by exact_mod_cast hm)
  have hs : √m ≤ √(m+1:ℕ) := sqrt_le_sqrt (by gcongr;omega)
  have h : 0 < √m := by positivity
  have hx : 0 ≤ 3-p := by linarith [hp.2]
  have hh : 1 ≤ √(m+1:ℕ) / √m := (one_le_div h).mpr hs
  have he : (√(m+1:ℕ)/√m)^(3-p) ≤ √(m+1:ℕ)/√m :=
    (rpow_le_rpow_of_exponent_le hh (by linarith [hp.1] : 3-p ≤ 1)).trans_eq (rpow_one _)
  have hf : rate (m+1) p = rate m p * (√(m+1:ℕ)/√m)^(3-p) := by
    rw [rate,rate,← mul_rpow (by positivity) (by positivity),mul_div_cancel₀ _ h.ne']
  have ha : rate m p ≤ rate (m+1) p := rpow_le_rpow h.le hs hx
  have hi := mul_le_mul_of_nonneg_left he (show 0 ≤ rate m p from rpow_nonneg h.le _)
  rw [← hf] at hi
  have hj := mul_le_mul_of_nonneg_right (rate_bounds hm hp).2 (sub_nonneg.mpr hh)
  rw [mul_sub (√m),mul_div_cancel₀ _ h.ne'] at hj
  rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr hs)]
  linarith only [hi,hj]

theorem wave_range {n : ℕ} (d : Fin n → ℝ) : waveCost d ∈ Icc (0:ℝ) 1 := by
  have h (x : ℝ) : kernel x ≤ 1 := by
    let t := (↑⌊(x+1)/2⌋:ℝ)
    have hl : t ≤ (x+1)/2 := Int.floor_le _
    have hu : (x+1)/2 < t+1 := Int.lt_floor_add_one _
    have h1 : (x-2*t)^2 ≤ 1 := by nlinarith
    change (1-(x-2*t)^2)^2 ≤ 1
    nlinarith [sq_nonneg (x-2*t)]
  unfold waveCost
  refine ⟨div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun b _ => h (value d b))

theorem ultra_limit {ι : Type*} (U : Ultrafilter ι) {x : ι → ℝ} {s : Set ℝ}
    (hs : IsCompact s) (hx : ∀ᶠ i in (U : Filter ι), x i ∈ s) :
    ∃ y ∈ s, Tendsto x (U : Filter ι) (𝓝 y) := by
  obtain ⟨y,hy,ht⟩ := hs.ultrafilter_le_nhds' (U.map x) (Ultrafilter.mem_map.mpr hx)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨y,hy,ht⟩

theorem ultra_top {ι : Type*} (U : Ultrafilter ι) {x : ι → ℝ}
    (hx : ∀ᶠ i in (U : Filter ι), 1 ≤ x i) :
    (∃ y : ℝ, 1 ≤ y ∧ Tendsto x (U : Filter ι) (𝓝 y)) ∨ Tendsto x (U : Filter ι) atTop := by
  by_cases h : ∀ b : ℝ, ∀ᶠ i in (U : Filter ι), b ≤ x i
  · exact Or.inr (tendsto_atTop.mpr h)
  push Not at h
  obtain ⟨b,hb⟩ := h
  have hi : ∀ᶠ i in (U : Filter ι), x i ∈ Icc (1:ℝ) b := by
    filter_upwards [hx,hb] with i h1 h2
    exact ⟨h1,by linarith⟩
  obtain ⟨y,hy,ht⟩ := ultra_limit U isCompact_Icc hi
  exact Or.inl ⟨y,hy.1,ht⟩

variable {ι : Type*} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ} {a : ∀ i, Pattern (n i)}
  {B b : ℝ}

theorem rate_difference (hn : Tendsto n L atTop) (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3) :
    Tendsto (fun i => rate (n i) (r i) - rate (n i+1) (r i)) L (𝓝 0) := by
  have hh := (tendsto_natCast_atTop_atTop.comp (add_top hn 1)).const_div_atTop (1:ℝ)
  have ht := hh.sqrt
  rw [sqrt_zero] at ht
  refine negligible ?_ ht
  filter_upwards [hp,hn.eventually (eventually_gt_atTop 0)] with i hi hi'
  apply (rate_step hi' hi).trans
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (sqrt_step _)

theorem rate_finite (hn : Tendsto n L atTop) (hb : 1 ≤ b)
    (hr : Tendsto (fun i => rate (n i) (r i)) L (𝓝 b)) : Tendsto r L (𝓝 3) := by
  have ht := ((hr.log (by linarith)).const_mul 2).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have he := ht.const_sub 3
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
  have hl : 0 < log (n i) := log_pos (by exact_mod_cast hi)
  simp only [Function.comp_apply,rate_log (by omega : 0 < n i)]
  field_simp
  ring

theorem central_limit (hn : Tendsto n L atTop) (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3)
    (hB : ∀ᶠ i in L, (a i).w ≤ B) :
    Tendsto (fun i => (a i).H (r i) - (a i).C*A (r i)) L (𝓝 0) := by
  let R := 1+√B
  have hR : 1 ≤ R := le_add_of_nonneg_right (sqrt_nonneg _)
  refine negligible ?_ ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop
    (12*R^4*B*major))
  filter_upwards [hp,hB,big_length hn hB] with i hi hb hm
  have hw := (a i).w_nn
  have he : (a i).w ≤ (R-1)^2 := by unfold R; rw [add_sub_cancel_left,sq_sqrt (hw.trans hb)];exact hb
  refine ((a i).H_error hR he (by linarith) hi).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity)) major_nn) (by positivity)

theorem relative_H (hn : Tendsto n L atTop) (hp : ∀ᶠ i in L, r i ∈ Icc (2:ℝ) 3)
    (hw : Tendsto (fun i => (a i).w) L (𝓝 0)) (h0 : ∀ᶠ i in L, 0 < (a i).w) :
    Tendsto (fun i => (a i).H (r i)/(a i).w - (a i).C/(a i).w*A (r i)) L (𝓝 0) := by
  have hB := hw.eventually_le_const zero_lt_one
  refine negligible ?_ ((tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (12*2^4*major))
  filter_upwards [hp,hB,h0,big_length hn hB] with i hi hb h' hm
  have hh := (a i).H_error (show (1:ℝ) ≤ 2 by norm_num) (by linarith) (by linarith) hi
  rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos h',div_le_iff₀ h']
  exact hh.trans_eq (by simp only [Function.comp_apply];ring)
end EK.Transition
