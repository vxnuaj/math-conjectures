import SmallCaps.InverseContact
import SmallCaps.TailPoly

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

open SmallCaps.Tilt

theorem sin_five (hx : 0 ≤ x) : sin x ≤ x-x^3/6+x^5/120 := by
  let F := fun y : ℝ => y-y^3/6+y^5/120-sin y
  have hd (y : ℝ) : HasDerivAt F (1-y^2/2+y^4/24-cos y) y := by
    have h := hasDerivAt_id' y
    convert ((h.fun_sub ((h.fun_pow 3).div_const 6)).fun_add ((h.fun_pow 5).div_const 120)).fun_sub
      (hasDerivAt_sin y) using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := F) hd (by simp [F]) (fun _ h => sub_nonneg.mpr (cos_upper h)) hx)

theorem cos_six (hx : 0 ≤ x) : 1-x^2/2+x^4/24-x^6/720 ≤ cos x := by
  let F := fun y : ℝ => cos y-(1-y^2/2+y^4/24-y^6/720)
  have hd (y : ℝ) : HasDerivAt F (y-y^3/6+y^5/120-sin y) y := by
    have h := hasDerivAt_id' y
    convert (hasDerivAt_cos y).fun_sub (((((h.fun_pow 2).div_const 2).const_sub 1).fun_add
      ((h.fun_pow 4).div_const 24)).fun_sub ((h.fun_pow 6).div_const 720)) using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := F) hd (by simp [F]) (fun _ h => sub_nonneg.mpr (sin_five h)) hx)

def model (x : ℝ) := -(x^2/2+x^4/12)

theorem corrected (x : ℝ) : |cos x-exp (model x)| ≤ 2*x^6 := by
  have hg : 0 ≤ x^2/2+x^4/12 := by positivity
  have h6 : 0 ≤ x^6 := by positivity
  unfold model
  rcases le_total 1 (x^2) with h|h
  · have hl : 1 ≤ x^6 := by
      rw [show x^6 = (x^2)^3 by ring]
      exact one_le_pow₀ h
    apply (abs_sub _ _).trans
    rw [abs_of_pos (exp_pos _)]
    linarith only [hl,abs_cos_le_one x,exp_le_one_iff.mpr (neg_nonpos.mpr hg)]
  have h8 : x^8 ≤ x^6 := by linarith only [mul_le_mul_of_nonneg_right h h6]
  have h9 := pow_le_pow_left₀ hg (show x^2/2+x^4/12 ≤ x^2 by
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x),sq_nonneg x]) 3
  have hL := cos_six (abs_nonneg x)
  have hU := cos_upper (abs_nonneg x)
  rw [cos_abs,sq_abs,Even.pow_abs (show Even 4 by decide),Even.pow_abs (show Even 6 by decide)] at hL
  rw [cos_abs,sq_abs,Even.pow_abs (show Even 4 by decide)] at hU
  rw [abs_le]
  constructor
  · linarith only [exp_neg_upper hg,hL,h8,h6]
  linarith only [GV.exp_cubic hg,hU,h9,h6,show 0 ≤ x^8 by positivity]

def damp (x : ℝ) := -(sin x^2/2)

theorem cos_damped (x : ℝ) : |cos x| ≤ exp (damp x) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs,sq (exp _),← exp_add]
  unfold damp
  linarith only [add_one_le_exp (-(sin x^2/2)+ -(sin x^2/2)),sin_sq_add_cos_sq x]

theorem model_damped (x : ℝ) : model x ≤ damp x := by
  unfold model damp
  linarith only [sin_sq_le_sq (x := x),show 0 ≤ x^4 by positivity]

theorem damp_min (x : ℝ) : -1 ≤ damp x := by
  unfold damp
  linarith only [pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 2,sq_abs (sin x)]

end SmallCaps.QI

