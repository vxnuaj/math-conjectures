import SmallCaps.OddDual

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v : ℝ}

/-! Apply s d/ds twice to the modular identity. -/
def lhs₁ (s : ℝ) := 4*s*(part 0 (prec s)-2*prec s*part 1 (prec s))
def rhs₁ (s : ℝ) := -2*dc s*reflD (dc s)
def lhs₂ (s : ℝ) := 4*s*(part 0 (prec s)-8*prec s*part 1 (prec s)
  +4*(prec s)^2*part 2 (prec s))
def rhs₂ (s : ℝ) := 4*dc s*reflD (dc s)+4*(dc s)^2*reflDD (dc s)

theorem prec_pos (hs : 0 < s) : 0 < prec s := by unfold prec; positivity
theorem dc_pos (hs : 0 < s) : 0 < dc s := by unfold dc; positivity

theorem prec_d (hs : 0 < s) : HasDerivAt prec (2*prec s/s) s := by
  have he := (hasDerivAt_pow 2 s).const_mul π
  convert he using 1 <;> try rfl
  unfold prec
  norm_num
  field_simp

theorem dc_d (hs : 0 < s) : HasDerivAt dc (-2*dc s/s) s := by
  have he := (hasDerivAt_const s π).div ((hasDerivAt_pow 2 s).const_mul 4) (by positivity)
  convert he using 1 <;> try rfl
  unfold dc
  norm_num
  field_simp

theorem part_d (k : ℕ) (hs : 0 < s) :
    HasDerivAt (fun x => part k (prec x)) (-part (k+1) (prec s)*(2*prec s/s)) s :=
  (series_deriv odd_inj k (prec_pos hs)).comp s (prec_d hs)

theorem lhs_first (hs : 0 < s) :
    HasDerivAt (fun y => 4*y*part 0 (prec y)) (lhs₁ s/s) s := by
  have he := ((hasDerivAt_id' s).const_mul 4).fun_mul (part_d 0 hs)
  convert he using 1 <;> try rfl
  unfold lhs₁
  norm_num
  field_simp
  ring

theorem rhs_first (hs : 0 < s) :
    HasDerivAt (fun y => reflected (dc y)) (rhs₁ s/s) s := by
  have he := (reflected_deriv (dc_pos hs)).comp s (dc_d hs)
  convert he using 1 <;> try rfl
  unfold rhs₁
  ring

theorem lhs_second (hs : 0 < s) : HasDerivAt lhs₁ (lhs₂ s/s) s := by
  have he := ((hasDerivAt_id' s).const_mul 4).fun_mul ((part_d 0 hs).fun_sub
    (((prec_d hs).const_mul 2).fun_mul (part_d 1 hs)))
  convert he using 1 <;> try rfl
  unfold lhs₂
  norm_num
  field_simp
  ring

theorem rhs_second (hs : 0 < s) : HasDerivAt rhs₁ (rhs₂ s/s) s := by
  have he := ((dc_d hs).const_mul (-2)).fun_mul
    ((reflD_deriv (dc_pos hs)).comp s (dc_d hs))
  convert he using 1 <;> try rfl
  unfold rhs₂
  simp only [Function.comp_apply]
  field_simp
  ring

theorem euler_first (hs : 0 < s) : lhs₁ s = rhs₁ s := by
  have he := (lhs_first hs).unique ((rhs_first hs).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with z hz
    exact modular hz))
  exact (div_left_inj' hs.ne').mp he

theorem euler_second (hs : 0 < s) : lhs₂ s = rhs₂ s := by
  have he := (lhs_second hs).unique ((rhs_second hs).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with z hz
    exact euler_first hz))
  exact (div_left_inj' hs.ne').mp he

theorem hermite (hs : 0 < s) (hr : 1 ≤ dc s) :
    3*part 0 (prec s)-12*(prec s)*part 1 (prec s)+4*(prec s)^2*part 2 (prec s) < 0 := by
  have he := euler_first hs
  have hh := euler_second hs
  unfold lhs₁ rhs₁ at he
  unfold lhs₂ rhs₂ at hh
  apply lt_of_mul_lt_mul_left _ hs.le
  have hv := mul_neg_of_pos_of_neg (sq_pos_of_pos (dc_pos hs)) (reflected_concave hr)
  linarith only [he,hh,hv]

end SmallCaps.OddLaw

