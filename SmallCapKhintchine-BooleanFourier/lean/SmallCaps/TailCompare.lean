import SmallCaps.TailPoly

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}
variable {p w d m s : ℝ}

def coarse := 7203000 + 300*budget
def fine := 2*coarse+110000000

theorem coarse_pos : 0 < coarse := by unfold coarse; linarith only [budget_nn]
theorem fine_pos : 0 < fine := by unfold fine; linarith only [coarse_pos]

theorem Range.price (H : Range p w d m) : budget*(d*p^3) ≤ 300*budget*p^5 := by
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H.dsmall
    (pow_nonneg H.pos.le 3)) budget_nn]

theorem Range.divide_m (H : Range p w d m) {r : ℝ} (hr : exp d*r*m ≤ coarse*p^5) :
    r ≤ 2*coarse*p^5 := by
  have hp := H.pos
  have hc := coarse_pos
  rcases le_total r 0 with h|h
  · exact h.trans (by positivity)
  have hi := mul_le_mul (one_le_exp_iff.mpr H.dp) H.mlow (by norm_num) (exp_pos _).le
  linarith only [hr,mul_le_mul_of_nonneg_right hi h]

theorem Range.upper (H : Range p w d m) {r : ℝ} (hs : s ≤ w^2/6*p^4)
    (hr : exp d*r*m ≤ m+(w*p^2+w^2/3*p^4)+s+budget*(d*p^3)) :
    r ≤ series p w+fine*p^5 := by
  have hp := H.pos
  have hi : r-exp (-d)*enhance p w ≤ 2*coarse*p^5 := by
    apply H.divide_m
    rw [mul_sub,← mul_assoc (exp d) (exp _),← exp_add,add_neg_cancel,exp_zero,one_mul]
    have hm := (abs_le.mp H.mills_cost).2
    unfold gross at hm
    unfold coarse
    linarith only [hr,hs,H.price,hm,H.powers (by decide : 5 ≤ 6),pow_pos hp 5]
  unfold fine
  linarith only [hi,(abs_le.mp H.exp_poly).2,H.powers (by decide : 5 ≤ 6)]

theorem Range.lower (H : Range p w d m) {r : ℝ} (hs : w^2/6*p^4-7200000*p^6 ≤ s)
    (hr : m+(w*p^2+w^2/3*p^4)+s-budget*(d*p^3) ≤ exp d*r*m) :
    series p w-fine*p^5 ≤ r := by
  have hp := H.pos
  have hi : exp (-d)*enhance p w-r ≤ 2*coarse*p^5 := by
    apply H.divide_m
    rw [mul_sub,← mul_assoc (exp d) (exp _),← exp_add,add_neg_cancel,exp_zero,one_mul]
    have hm := (abs_le.mp H.mills_cost).1
    unfold gross at hm
    unfold coarse
    linarith only [hr,hs,H.price,hm,H.powers (by decide : 5 ≤ 6),pow_pos hp 5]
  unfold fine
  linarith only [hi,(abs_le.mp H.exp_poly).1,H.powers (by decide : 5 ≤ 6)]

theorem series_upper (H : Band a t h) (hw : spacing t h ≤ 60) :
    rat a t ≤ series t⁻¹ (spacing t h) + fine*t⁻¹^5 := by
  have hr := band_range H hw
  apply hr.upper (shift_upper hr H.tpos)
  rw [← adj_eq H.tpos,inv_pow,← div_eq_mul_inv]
  exact (spectral_bound H).1

theorem series_lower (H : Band (equalRow n) t h) (hw : spacing t h ≤ 60)
    (hh : h = 1/√n) (ha : aligned (equalRow n) t h) :
    series t⁻¹ (spacing t h) - fine*t⁻¹^5 ≤ rat (equalRow n) t := by
  have hr := band_range H hw
  apply hr.lower (shift_lower hr H.tpos (unit_size H.unit) hh)
  rw [← adj_eq H.tpos,inv_pow,← div_eq_mul_inv]
  exact (spectral_bound H).2 ha

end SmallCaps.GV

