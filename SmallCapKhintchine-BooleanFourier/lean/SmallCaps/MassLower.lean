import SmallCaps.MassDrift

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem Zone.odd (p : Zone A β a w x y s) (he : x*y^2=s^10)
    (hh : H β ≤ 40*s^4) (hd : y ≤ |x-((size β:ℝ)-H β)|)
    (hz : z ≤ 1) (hr : z ≤ ((size β:ℝ)+H β)/x-300000/s) :
    oddCost*z*s^4 ≤ total true β a w x := by
  have hx := p.xp
  have hs := p.sp
  have hy := p.off
  have hn := p.nn
  have hu := H_nn β
  have hl : H β^2/x ≤ 40000/s*y := by
    rw [div_le_iff₀ hx,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hs]
    apply le_of_mul_le_mul_right _ hy
    have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hh 2)
      (mul_nonneg hs.le hy.le)
    have ht := mul_le_mul_of_nonneg_left p.span (show 0 ≤ s^9 by positivity)
    linarith only [hb,ht,he,pow_le_pow_right₀ p.large (show 9 ≤ 10 by decide),
      show 0 ≤ s^9 by positivity]
  have hg : z ≤ 4*|a*linearTerm β w/y| := by
    rw [abs_div,abs_of_pos hy,← mul_div_assoc,le_div_iff₀ hy]
    have hm := mul_le_mul_of_nonneg_left hd p.weight
    rw [← abs_of_nonneg p.weight,← abs_mul,p.equation] at hm
    have ht := (hm.trans (abs_add_le _ _)).trans
      (add_le_add (abs_sub _ _) p.err)
    rw [abs_of_nonneg (by positivity : 0 ≤ H β^2/x),mul_assoc (4:ℝ),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at ht
    rw [abs_of_nonneg p.weight] at ht
    have hd' : 300000/s=40000/s+260000/s := by ring
    rw [hd'] at hr
    linarith only [mul_le_mul_of_nonneg_right hr hy.le,ht,hl]
  have hc : (a*linearTerm β w/y)^4 ≤ (H β/s^4)^3*(x*a^2/s^4)^2 := by
    have hq : x^2*y^4=s^20 := by
      rw [show y^4=(y^2)^2 by ring,← mul_pow,he,← pow_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (linear_odd β p.unit)
      (show 0 ≤ a^4*s^20 by positivity),
      congrArg (fun r => H β^3*a^4*r) hq]
  rw [← le_div_iff₀ (by positivity),total,if_pos rfl,add_div,mul_div_assoc,
    mul_assoc (2:ℝ),mul_div_assoc]
  exact odd_opt (by positivity) (by positivity) hc hz hg

theorem Zone.back (p : Zone A β a w x y s) (he : x*y=s^8)
    (hd : x-((size β:ℝ)-H β) ≤ -y)
    (hz : z ≤ 1) (hr : z ≤ ((size β:ℝ)+H β)/x-300000/s) :
    evenCost*z*s^5 ≤ total false β a w x := by
  have hx := p.xp
  have hs := p.sp
  have hy := p.off
  have hn := p.nn
  have hu := H_nn β
  have hv := moment_positive w
  have hg : z ≤ 4*(a*linearTerm β w/y)-(H β/s^4)^2 := by
    rw [div_pow,← pow_mul,show 4*2=8 by rfl,← he]
    have ht := mul_le_mul_of_nonneg_left hd p.weight
    rw [p.equation] at ht
    rw [← mul_div_assoc,div_mul_eq_div_div,← sub_div,le_div_iff₀ hy]
    have hd' : 260000/s ≤ 300000/s := div_le_div_of_nonneg_right (by norm_num) hs.le
    linarith only [ht,(abs_le.mp p.err).1,mul_le_mul_of_nonneg_right hr hy.le,
      mul_le_mul_of_nonneg_right hd' hy.le]
  have hc : (a*linearTerm β w/y)^4 ≤ 2*(H β/s^4)^3*(x*a*moment w/s^5)^4 := by
    have hq : x^4*y^4=s^32 := by rw [← mul_pow,he,← pow_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (linear_even β w)
      (show 0 ≤ a^4*s^32 by positivity),
      congrArg (fun r => 2*H β^3*a^4*moment w^4*r) hq]
  have hm := even_opt (by positivity) hc hz hg
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hm
  simp only [total,Bool.false_eq_true,if_false]
  linarith only [hm,hu]


theorem Zone.front (p : Zone A β a w x y s) (he : x*y=s^8)
    (hh : H β ≤ 40*s^4) (ha : x*a ≤ 40*s^4)
    (hd : y ≤ x-((size β:ℝ)-H β))
    (hz : z ≤ 1) (hr : z ≤ ((size β:ℝ)+H β)/x-300000/s) :
    4/3*z*s^4 ≤ total false β a w x := by
  have hx := p.xp
  have hs := p.sp
  have hy := p.off
  have hn := p.nn
  have hu := H_nn β
  have hv := moment_positive w
  have hc : |linearTerm β w| ≤ 40*s^3 := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show (4:ℕ)≠0 by decide)).mp
    rw [Even.pow_abs (by decide : Even (4:ℕ))]
    apply ((linear_odd β p.unit).trans (pow_le_pow_left₀ hu hh 3)).trans
    linarith only [show 0 ≤ s^12 by positivity]
  have hm : a ≤ 40*y/s^4 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < s^4 by positivity)
    have hq : s^8*a ≤ 40*s^4*y := by
      rw [← he]
      linarith only [mul_le_mul_of_nonneg_right ha hy.le]
    linarith only [hq]
  have hl : -(4*a*linearTerm β w) ≤ 40000/s*y := by
    rw [← mul_neg,mul_assoc]
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hc) hn).trans
        (mul_le_mul_of_nonneg_right hm (by positivity)))
      (by norm_num : (0:ℝ) ≤ 4)).trans
    field_simp
    norm_num
  have hg : z ≤ (H β/s^4)^2 := by
    rw [div_pow,← pow_mul,show 4*2=8 by rfl,← he,div_mul_eq_div_div,le_div_iff₀ hy]
    have ht := mul_le_mul_of_nonneg_left hd p.weight
    rw [p.equation] at ht
    have hd' : 300000/s=40000/s+260000/s := by ring
    rw [hd'] at hr
    linarith only [ht,(abs_le.mp p.err).2,mul_le_mul_of_nonneg_right hr hy.le,hl]
  have hb : z ≤ H β/s^4 := by
    rcases le_total 1 (H β/s^4) with h1|h1
    · exact hz.trans h1
    exact hg.trans (sq_le (by positivity) h1)
  rw [le_div_iff₀ (by positivity)] at hb
  simp only [total,Bool.false_eq_true,if_false]
  linarith only [hb,show 0 ≤ x*a*moment w by positivity]

end SmallCaps.Grid

