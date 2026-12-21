import SmallCaps.InverseForward

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

open Complex (I)

/-! Apply a real tilt to a different row from the Fourier variable.
All vectors here are allowed to be dependent. -/

theorem complex_mgf (z : Fin n → ℂ) (s : Finset (Fin n)) :
    (∑ x : Cube n, Complex.exp (∑ i ∈ s, z i*X x i)) =
      2^n * ∏ i ∈ s, Complex.cosh (z i) := by
  induction s using Finset.induction_on with
  | empty => simp [Cube]
  | @insert i s hi ih =>
    let P := fun x : Cube n => Complex.exp (∑ j ∈ insert i s, z j*X x j)
    have h (x : Cube n) : P x + P (flip i x) =
        (2 * Complex.cosh (z i)) * Complex.exp (∑ j ∈ s, z j*X x j) := by
      have e : (∑ j ∈ s, z j * X (flip i x) j) = ∑ j ∈ s, z j * X x j := by
        apply sum_congr rfl
        intro j hj
        have hn : j ≠ i := by rintro rfl; contradiction
        simp [X,flip,hn]
      unfold P
      rw [sum_insert hi,sum_insert hi,e,X_flip,Complex.exp_add,Complex.exp_add,Complex.cosh]
      cases hx : x i <;> simp [X,hx] <;> ring
    have hf := sum_congr (s₁ := univ) rfl (fun j _ => h j)
    rw [sum_add_distrib,Equiv.sum_comp,← mul_sum,ih] at hf
    rw [prod_insert hi]
    change (∑ x, P x) = _
    linear_combination (norm := ring) hf / 2

theorem mixed_bound (x y : ℝ) : ‖Complex.cosh ((x:ℂ)+y*I)‖ ≤ exp (x^2-sin y^2/2) := by
  have h1 : cosh x ≤ exp (x^2/2) := by
    rw [← log_le_iff_le_exp (cosh_pos _)]
    obtain ⟨h,h'⟩ := Tilt.scalar_bounds x
    unfold Tilt.loss at h'
    linarith only [h,h',mul_nonneg (sq_nonneg x) (sq_nonneg (tanh x))]
  rw [Tilt.factor_cosh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cosh_pos _)]
  apply (mul_le_mul h1 (Tilt.factor_bound x y) (norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,Tilt.damping,Tilt.variance]
  apply exp_le_exp.mpr
  linarith only [Tilt.tanh_le_square x,mul_le_of_le_one_right (sq_nonneg (tanh x))
    (show sin y^2 ≤ 1 by linarith only [sq_nonneg (cos y),sin_sq_add_cos_sq y])]

def mixed (w d : Vec n) (t : ℝ) : ℂ :=
  ∏ i, Complex.cosh ((w i:ℂ) + ↑(d i*t)*I)

theorem mixed_norm (w d : Vec n) (t : ℝ) :
    ‖mixed w d t‖ ≤ exp (normSq w-diss d t/2) := by
  rw [mixed,norm_prod,normSq,diss,sum_div,← sum_sub_distrib,exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => mixed_bound _ _)

theorem mixed_sum (w d : Vec n) (t : ℝ) :
    (∑ x, Complex.exp ((lin w x:ℂ) + ↑(lin d x*t)*I)) = 2^n * mixed w d t := by
  rw [mixed,← complex_mgf (fun i => (w i:ℂ) + ↑(d i*t)*I) univ]
  apply sum_congr rfl
  intro x _
  congr 1
  simp only [lin,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring


theorem mixed_real (w d : Vec n) (t c : ℝ) :
    E (fun x => exp (lin w x)*cos (lin d x*t+c)) ≤ exp (normSq w-diss d t/2) := by
  have he (x : Cube n) : exp (lin w x)*cos (lin d x*t+c) =
      (Tilt.rot c * Complex.exp ((lin w x:ℂ) + ↑(lin d x*t)*I)).re := by
    rw [Tilt.rot,← Complex.exp_add,Complex.exp_re]
    simp [add_comm]
  simp_rw [E,he,← Complex.re_sum,← mul_sum,mixed_sum]
  rw [mul_left_comm,← Complex.ofReal_ofNat (n := 2),← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Tilt.rot_norm,one_mul]
  exact mixed_norm _ _ _

/-- Only the central interval is needed for concentration. -/
structure Central (d : Vec n) (B : ℝ) : Prop where
  pos : 0 < B
  center : ∀ {t : ℝ}, |t| ≤ 1/2 → (t/B)^2/2 ≤ diss d t

theorem Row.central (H : Row d B) : Central d B := ⟨H.pos,fun {_} h => H.center h⟩

theorem Central.cos_bound (H : Central d B) (hw : normSq w ≤ 1) (ha : 0 < a)
    (hu : a ≤ 1) (ht : t ∈ box) (c : ℝ) :
    E (fun x => exp (lin w x)*cos ((a*lin d x+c)*t)) ≤
      3*QI.normal (2*B/a) 0 t := by
  have hh : |a*t| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos ha]
    linarith only [mul_le_of_le_one_left (abs_nonneg t) hu,
      show |t| ≤ 1/4 from abs_le.mpr ht]
  simp_rw [show ∀ y : ℝ, (a*y+c)*t = y*(a*t)+c*t by intros; ring]
  apply (mixed_real w d (a*t) (c*t)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
    (normal_pos _ _ _).le)
  have hb := H.pos
  rw [normal_zero,env,← exp_add,exp_le_exp,show t/(2*B/a)=(a*t/B)/2 by field_simp]
  linarith only [hw,H.center hh,sq_nonneg (a*t/B)]

end SmallCaps.QI

