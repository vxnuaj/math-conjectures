import SmallCaps.GridMix

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def wave (β : Fin n → ℕ) (w : Vec n) (u t : ℝ) :=
  QI.shifted (coeffs β) (fun i => u*w i) t

theorem cf_le (w : Vec n) (u : ℝ) : |cubeCos w u| ≤ 1 :=
  (QI.cos_decay _ _).trans (exp_le_one_iff.mpr (by unfold QI.diss; apply neg_nonpos.mpr; positivity))

theorem small_coord (hd : fourth d ≤ B) (i : Fin n) : |d i| ≤ √(√B) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  apply le_sqrt_of_sq_le
  rw [← pow_mul]
  exact le_trans (single_le_sum (f := fun j => d j^4) (fun _ _ => by positivity)
    (mem_univ i)) hd

theorem unit_coord (hw : normSq w ≤ 1) (i : Fin n) : |w i| ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,one_pow]
  exact le_trans (single_le_sum (f := fun j => w j^2) (fun _ _ => by positivity)
    (mem_univ i)) hw

def rate (B s u : ℝ) :=
  2*(√(√B)*|u|)*(s^2+u^2)*exp (s^2+u^2)*exp ((s^2+u^2)+1) + B/8*exp 1

theorem scaled_prod (he : QI.orth d w) (hn : normSq d = s^2)
    (hd : fourth d ≤ B) (hw : normSq w ≤ 1) (u : ℝ) :
    |QI.shifted d (fun i => u*w i) 1 - Tilt.bell s*cubeCos w u| ≤ rate B s u := by
  have ht : normSq d+normSq (fun i => u*w i) ≤ s^2+u^2 := by
    rw [hn,QI.scaled_norm]
    exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) hw)
  have hm (i) : |d i| * |u*w i| ≤ √(√B)*|u| := by
    rw [abs_mul]
    exact mul_le_mul (small_coord hd i) (mul_le_of_le_one_right (abs_nonneg _) (unit_coord hw i))
      (by positivity) (sqrt_nonneg _)
  have hh := mixed_prod (QI.scaled_orth he u) ht (by positivity) hm
  have hf := bell_prod d
  rw [hn] at hf
  have hc := cf_le w u
  rw [QI.signed_prod] at hc ⊢
  simp only [QI.shifted,mul_one,mul_comm (w _) u] at hc ⊢
  apply (abs_sub_le _ ((∏ i, cos (d i))*(∏ i, cos (u*w i))) _).trans
  apply add_le_add hh
  rw [← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans (hf.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (by norm_num)) (exp_pos _).le))

theorem wave_bound (hk : 0 < size β) (ht : theta β ≤ 1)
    (he : QI.orth (coeffs β) w) (hw : normSq w ≤ 1) (s u : ℝ) :
    |wave β w u (s/√(size β:ℝ))-Tilt.bell s*cubeCos w u| ≤
      rate (2*s^4/size β) s u := by
  let d : Vec n := fun i => coeffs β i*(s/√(size β:ℝ))
  have hd : QI.orth d w := by
    unfold QI.orth d
    simp_rw [mul_right_comm _ (s/√(size β:ℝ)) (w _),← sum_mul,
      show ∑ i, coeffs β i*w i=0 from he,zero_mul]
  have hn : normSq d = s^2 := by
    simp only [normSq,d,mul_pow,← sum_mul,div_pow]
    rw [← normSq,size_norm,sq_sqrt (by positivity)]
    field_simp
  have h1 : fourth (coeffs β) ≤ 2*size β := by
    rw [theta,div_le_iff₀ (by positivity),H_eq] at ht
    linarith only [ht]
  have hq : fourth d ≤ 2*s^4/size β := by
    simp only [fourth,d,mul_pow,← sum_mul,div_pow,
      show √(size β:ℝ)^4=(size β:ℝ)^2 by rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity)]]
    rw [← fourth]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ s^4 by positivity)]
  simpa only [wave,QI.shifted,d,mul_one] using scaled_prod hd hn hq hw u


theorem lattice_diss (hk : 0 < size β) (hu : theta β ≤ 1) (ht : t ∈ arc) :
    size β*t^2/8 ≤ QI.diss (coeffs β) t := by
  have hm := core_large hk hu
  have he : (count β:ℝ)*sin t^2 ≤ QI.diss (coeffs β) t := by
    have hh : (count β:ℝ)*sin t^2 = ∑ i ∈ core β, sin (coeffs β i*t)^2 := by
      rw [count,← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by simp [coeffs,core_mem.mp hi]
    rw [hh]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  linarith only [he,mul_le_mul hm (pow_le_pow_left₀ ht.1.le (arg_bound ht) 2)
    (sq_nonneg _) (by positivity)]

theorem wave_decay (hk : 0 < size β) (hu : theta β ≤ 1) (hw : normSq w ≤ 1)
    (hs : s/√(size β:ℝ) ∈ arc) (u : ℝ) :
    |wave β w u (s/√(size β:ℝ))| ≤ exp (u^2/2)*exp (-(1/32)*s^2) := by
  apply (QI.shifted_decay _ _ _).trans
  rw [← exp_add,exp_le_exp,QI.scaled_norm]
  have hd := lattice_diss hk hu hs
  rw [div_pow,sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)] at hd
  linarith only [hd,mul_le_of_le_one_right (sq_nonneg u) hw]

end SmallCaps.Grid

