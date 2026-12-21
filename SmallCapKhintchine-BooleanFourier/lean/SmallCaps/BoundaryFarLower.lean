import SmallCaps.BoundaryOscillation

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem odd_boundary_lower (hs : 0 < s) (hh : h^2=s^10) :
    oddCost*s^4 ≤ boundary true h := by
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,β,w,hp,rfl⟩
  have hn := hp.pos
  have hl := hp.nonzero
  have hc : (1/4:ℝ)^4 ≤ (H β/s^4)^3*(s^6/(16*linearTerm β w^2))^2 := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [linear_odd β hp.unit.le]
  have ht := odd_opt (by positivity) (by positivity) hc (z:=1) le_rfl (by norm_num)
  rw [mul_one] at ht
  simp only [tariff,if_true,hh]
  rw [← le_div_iff₀ (by positivity)]
  exact ht.trans (le_of_eq (by field_simp; ring))

theorem negative_boundary_lower (hs : 0 < s) :
    evenCost*s^5 ≤ boundary false (-(s^8)) := by
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,β,w,hp,rfl⟩
  have hl := zero_lt_one.trans_le hp.force
  have hc : (|linearTerm β w|/s^3)^4 ≤ 2*(H β/s^4)^3*moment w^4 := by
    rw [div_pow,Even.pow_abs (by decide : Even (4:ℕ))]
    field_simp
    linarith only [linear_even β w]
  have ht := even_young (moment_positive w) hc
  simp only [tariff,Bool.false_eq_true,if_false,sub_neg_eq_add,
    abs_of_nonneg (show 0 ≤ H β^2+s^8 by positivity)]
  apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) hp.pos.le)
  field_simp at ht ⊢
  linarith only [ht]

theorem positive_boundary_lower (s : ℝ) :
    4/3*s^4 ≤ boundary false (s^8) := by
  apply le_csInf (tariffs_nonempty _ _)
  rintro _ ⟨_,β,w,hp,rfl⟩
  apply le_trans _ (hp.even_le _)
  have hn := hp.pos
  rcases le_total (s^4) (H β) with he|he
  · exact le_add_of_le_of_nonneg (by linarith only [he]) (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr (by
    simpa only [← pow_mul] using pow_le_pow_left₀ hn.le he 2))]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he hn.le,sq_nonneg (H β-s^4)]

theorem tied_control (hx : 1 ≤ x) (hd : |y| ≤ 2) (o : Bool) :
    |gain o x*y|/2 ≤ tiedCost o x y := by
  have hm : |y| ≤ 4*stepSq y := by
    rw [stepSq]
    apply abs_le.mpr
    exact ⟨by linarith only [le_max_right (y/2) (-y/4)],
      by linarith only [le_max_left (y/2) (-y/4),le_max_right (y/2) (-y/4)]⟩
  have hs := stepSq_nn y
  have hp := zero_lt_one.trans_le hx
  cases o
  · have hh : |y| ≤ 2*√2*√(stepSq y) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [mul_pow,mul_pow,sq_sqrt hs,sq_sqrt (by norm_num)]
      linarith only [mul_le_mul hd hm (abs_nonneg _) (by norm_num)]
    simp only [gain,tiedCost,Bool.false_eq_true,if_false,abs_mul,abs_of_pos hp]
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x*√2 by positivity),
      congrArg (fun t => x*t*√(stepSq y)) (sq_sqrt (by norm_num : (0:ℝ) ≤ 2)),
      show 0 ≤ x*√(stepSq y) by positivity]
  simp only [gain,tiedCost,if_true,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have ht : √x ≤ x := (sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hx]⟩)
  linarith only [mul_le_mul ht hm (abs_nonneg _) hp.le]

end SmallCaps.Grid

