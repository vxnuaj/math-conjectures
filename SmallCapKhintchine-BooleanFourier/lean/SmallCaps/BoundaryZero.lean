import SmallCaps.BoundaryOffer

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem nonlinear_eq (h : Form A β a w) :
    nonlinear β a w = ∑ i, (((2*(β i:ℝ)+a*w i)^2+2*(β i:ℝ)^2)*(a*w i)^2) := by
  have ho : ∑ i, 4*a*((β i:ℝ)*w i) = 0 := by
    rw [← mul_sum,show ∑ i, (β i:ℝ)*w i=0 from h.perp,mul_zero]
  rw [nonlinear,← sub_zero (fourth _-fourth _-_),← ho,fourth,fourth,linearTerm,
    mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [addRow,coeffs]
  ring

theorem nonlinear_pure (h : Form A β a w) (hz : H β=0) :
    nonlinear β a w ≤ ((2+a)^2+2)*a^2 := by
  have ha := h.nn
  have h1 : normSq (fun i => a*w i) ≤ a^2 := by
    rw [QI.scaled_norm]; exact mul_le_of_le_one_right (sq_nonneg _) h.unit
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2+a)^2+2 by positivity))
  rw [nonlinear_eq h,normSq,mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hp := coord_cost β i
  rw [hz,sqrt_zero,add_zero] at hp
  have hh : (β i:ℝ) ≤ 1 := by nlinarith only [hp]
  have hu : |2*(β i:ℝ)+a*w i| ≤ 2+a := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (by positivity),abs_mul,abs_of_nonneg ha]
    exact add_le_add (by linarith only [hh]) (mul_le_of_le_one_right ha (unit_coord h.unit _))
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  linarith only [hp,hv]

def fade (a x y : ℝ) := max (1+a^2/(2*y)) ((((2+a)^2+2)/(y/x)-2)/4)

theorem Form.pure (h : Form A β a w) (hx : 0 < x) (he : x*fourth A=1)
    (hz : H β=0) :
    stepSq (x-size β) ≤ fade a x (size β)*a^2 := by
  have hi := h.pos
  have ht : 0 < (size β:ℝ)/x := by positivity
  have hl := linear_odd β h.unit
  rw [hz,zero_pow (by decide : 3≠0)] at hl
  have h0 : linearTerm β w=0 := by
    by_contra hn
    exact (not_lt_of_ge hl) (pow_pos (sq_pos_of_ne_zero hn) 2 |>.trans_eq (by ring))
  have hh := h.shift hx he
  norm_num [hz,h0] at hh
  have hd : 0 ≤ nonlinear β a w := by rw [nonlinear_eq h]; positivity
  rw [stepSq,fade,max_mul_of_nonneg _ _ (sq_nonneg a)]
  apply max_le_max
  · apply le_of_mul_le_mul_left _ ht
    have hm : size β/(x:ℝ)*(1+a^2/(2*size β))*a^2 =
        (size β:ℝ)/x*a^2+a^4/x/2 := by field_simp
    rw [← mul_assoc,hm]
    linarith only [hh,hd]
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc,show ((size β:ℝ)/x)*((((2+a)^2+2)/((size β:ℝ)/x)-2)/4)=
      ((2+a)^2+2-2*((size β:ℝ)/x))/4 by
        rw [← mul_div_assoc,mul_sub,mul_div_cancel₀ _ ht.ne']; ring]
  linarith only [hh,nonlinear_pure h hz,show 0 ≤ a^4/x by positivity]

theorem Prescribed.fade_lim (hp : Prescribed o D bq aₙ W xₙ F) :
    Tendsto (fun i => fade (aₙ i) (xₙ i) (size (bq i))) F (𝓝 1) := by
  have ht := ((hp.small.pow 2).div_atTop (hp.top.const_mul_atTop
    (by norm_num : (0:ℝ)<2))).const_add 1
  have hh := (((((hp.small.const_add 2).pow 2).add_const 2).div hp.ratio
    one_ne_zero).sub_const 2).div_const 4
  have he := ht.max hh
  norm_num at he
  exact he


theorem pure_bound (h : Form A β a w) (hx : 0 < x) (he : x*fourth A=1)
    (hz : H β=0) (o : Bool) :
    tiedCost o x (x-size β) ≤ fade a x (size β)*total o β a w x := by
  have ha := h.nn
  have hg := h.pure hx he hz
  cases o
  · have hf : 1 ≤ fade a x (size β) :=
      le_max_of_le_left (le_add_of_nonneg_right (by positivity))
    have hp := zero_lt_one.trans_le hf
    have hl : √(stepSq (x-size β)) ≤ fade a x (size β)*a := by
      apply sqrt_le_iff.mpr
      rw [mul_pow]
      exact ⟨by positivity,hg.trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hf (by decide : 2≠0)) (sq_nonneg _))⟩
    have hm : a ≤ a*(√2*moment w) := by
      rcases h.length with ha'|ha'
      · simp [ha']
      apply le_mul_of_one_le_right ha
      have hh := szarek w
      have ht := moment_positive w
      rw [ha'] at hh
      apply (pow_le_pow_iff_left₀ zero_le_one (by positivity) (show (2:ℕ)≠0 by decide)).mp
      rw [one_pow,mul_pow,sq_sqrt (by norm_num)]
      exact hh
    simp only [total,tiedCost,Bool.false_eq_true,if_false,hz,mul_zero,zero_add]
    rw [div_le_iff₀ (by positivity)]
    have hu := hl.trans (mul_le_mul_of_nonneg_left hm hp.le)
    linarith only [mul_le_mul_of_nonneg_left hu hx.le]
  simp only [total,tiedCost,if_true,hz,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_left hg hx.le]

theorem Prescribed.pure_lower [F.IsCountablyGenerated] (hp : Prescribed o D bq aₙ W xₙ F)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, H (bq i)=0 →
      (1-c)*tiedCost o (xₙ i) (xₙ i-size (bq i)) ≤ xₙ i*loss o (D i) := by
  have he := (hp.fade_lim.const_mul (1-c)).eventually_le_const
    (by linarith only [hc] : (1-c)*1 < 1-c/2)
  filter_upwards [hp.form,hp.xpos,hp.fixed,hp.relative (half_pos hc),he] with i hf hx hq hi hh
  intro hz
  have ht := (mul_le_mul_of_nonneg_left (pure_bound hf hx hq hz o) (sub_nonneg.mpr hu))
  have hg : 0 ≤ total o (bq i) (aₙ i) (W i) (xₙ i) := by
    linarith only [hf.total_le hx o,H_nn (bq i),mul_nonneg hx.le (QI.power_nn o hf.nn)]
  linarith only [ht,mul_le_mul_of_nonneg_right hh hg,(abs_le.mp hi).1]

end SmallCaps.Grid

