import SmallCaps.GridInteger

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}

/-! Keep the lattice error proportional to its integer fourth excess,
even when only a bounded number of weights differ from one. -/
def poly (j : ℕ) (t : ℝ) :=
  1-j*t^2/2+(3*(j:ℝ)^2-2*j)*t^4/24

theorem poly_step (j : ℕ) (ht : t ∈ arc) :
    |poly j t*cos t-poly (j+1) t| ≤
      (((j:ℝ)+1)^3-j^3)*t^6 := by
  have h0 := ht.1
  have h1 := QI.cos_six h0.le
  have h2 := Tilt.cos_upper h0.le
  have h3 := one_sub_sq_div_two_le_cos (x := t)
  have h4 := cos_le_one t
  have h5 : 0 ≤ 3*(j:ℝ)^2-2*j := by
    rcases j with _|j
    · norm_num
    push_cast
    nlinarith
  have a := mul_le_mul_of_nonneg_left h2 (show 0 ≤ j*t^2 by positivity)
  have b := mul_le_mul_of_nonneg_left h3 (show 0 ≤ j*t^2 by positivity)
  have c := mul_le_mul_of_nonneg_left h3 (mul_nonneg h5 (show 0 ≤ t^4 by positivity))
  have d := mul_le_mul_of_nonneg_left h4 (mul_nonneg h5 (show 0 ≤ t^4 by positivity))
  unfold poly
  push_cast
  rw [abs_le]
  constructor <;> linarith only [h1,h2,a,b,c,d,show 0 ≤ t^6 by positivity,
    show 0 ≤ j*t^6 by positivity,show 0 ≤ (j:ℝ)^2*t^6 by positivity]

theorem poly_bound (j : ℕ) (ht : t ∈ arc) :
    |cos t^j-poly j t| ≤ (j:ℝ)^3*t^6 := by
  induction j with
  | zero => simp [poly]
  | succ j ih =>
    rw [pow_succ]
    apply (abs_sub_le _ (poly j t*cos t) _).trans
    rw [← sub_mul,abs_mul]
    push_cast
    linarith only [ih,poly_step j ht,mul_le_of_le_one_right
      (abs_nonneg (cos t^j-poly j t)) (abs_cos_le_one t)]

theorem sine_four (t : ℝ) : sin t^4 ≤ t^4 ∧ t^4-sin t^4 ≤ t^6 := by
  have h := sin_sq_le_sq (x := t)
  have h2 := mul_le_mul_of_nonneg_left (Tilt.sin_sq_lower t) (sq_nonneg t)
  constructor
  · simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (sin t)) h 2
  linarith only [h2,sq_nonneg (t^2-sin t^2),show 0 ≤ t^6 by positivity]

theorem theta_cost (j : ℕ) (ht : t ∈ arc) :
    |cos t^(j^2)-cos ((j:ℝ)*t) - ((j:ℝ)^4-j^2)/12*sin t^4|
      ≤ 200*(j:ℝ)^6*sin t^6 := by
  have hp : 0 ≤ (j:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.1.le
  have h1 := abs_le.mp (poly_bound (j^2) ht)
  unfold poly at h1
  push_cast at h1
  have h2 := QI.cos_six hp
  have h3 := Tilt.cos_upper hp
  have h4 : (j:ℝ)^4 ≤ (j:ℝ)^6 := by
    rcases j with _|j
    · norm_num
    exact pow_le_pow_right₀ (by exact_mod_cast (Nat.succ_pos j)) (by decide)
  have h5 : 0 ≤ (j:ℝ)^4-j^2 := by
    rcases j with _|j
    · norm_num
    exact sub_nonneg.mpr (pow_le_pow_right₀ (by exact_mod_cast (Nat.succ_pos j)) (by decide))
  have he := QI.arc_bound ht.1.le ht.2.le
  rw [abs_of_pos (sin_pos ht)] at he
  have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le he 6)
    (show 0 ≤ (j:ℝ)^6 by positivity)
  have hh := mul_le_mul h4 (sine_four t).2 (sub_nonneg.mpr (sine_four t).1) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2,h3,h6,hh,
    mul_nonneg h5 (sub_nonneg.mpr (sine_four t).1),
    mul_nonneg (sq_nonneg (j:ℝ)) (sub_nonneg.mpr (sine_four t).1),
    show 0 ≤ (j:ℝ)^6*t^6 by positivity,show 0 ≤ (j:ℝ)^6*sin t^6 by positivity]


theorem arg_bound (ht : t ∈ arc) : t ≤ 2*sin t := by
  simpa [abs_of_pos (sin_pos ht)] using QI.arc_bound ht.1.le ht.2.le

theorem atom_cost (x : ℝ) (ht : t ∈ arc) :
    |cos (x*t)-1| ≤ 2*x^2*sin t^2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  linarith only [one_sub_sq_div_two_le_cos (x := x*t),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (arg_bound ht) 2) (sq_nonneg x)]

theorem unit_cost (j : ℕ) (ht : t ∈ arc) :
    |cos t^j-1| ≤ 2*j*sin t^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := atom_cost 1 ht
    rw [one_mul] at hh
    rw [pow_succ]
    apply (abs_sub_le _ (1*cos t) _).trans
    rw [← sub_mul,abs_mul,one_mul]
    push_cast
    linarith only [ih,mul_le_of_le_one_right (abs_nonneg (cos t^j-1)) (abs_cos_le_one t),hh]

theorem sine_diff (hx : 0 ≤ x) (y : ℝ) :
    |sin x*cos y-x| ≤ x^3/6+x*y^2/2 := by
  apply (abs_sub_le _ (x*cos y) _).trans
  rw [← sub_mul,abs_mul,show x*cos y-x=x*(cos y-1) by ring,abs_mul,
    abs_of_nonneg hx,abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  have he := mul_le_of_le_one_right (abs_nonneg (sin x-x)) (abs_cos_le_one y)
  rw [abs_of_nonpos (sub_nonpos.mpr (sin_le hx))] at he ⊢
  linarith only [he,Tilt.sin_lower hx,mul_le_mul_of_nonneg_left
    (one_sub_sq_div_two_le_cos (x := y)) hx]

theorem odd_cost (hx : 1 ≤ x) (ht : t ∈ arc) :
    |sin (x*t)*cos t-x*(sin t*cos (x*t))| ≤ 12*x^3*sin t^3 := by
  have hp : 0 ≤ x := by linarith
  have hh := mul_nonneg hp ht.1.le
  apply (abs_sub_le _ (x*t) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg hp,abs_sub_comm t]
  have h1 := mul_le_mul_of_nonneg_left (sine_diff ht.1.le (x*t)) hp
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx
    (by decide : 1 ≤ 3)) (pow_nonneg ht.1.le 3)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le (arg_bound ht) 3)
    (pow_nonneg hp 3)
  linarith only [sine_diff hh t,h1,h2,h3,mul_nonneg (pow_nonneg hp 3)
    (pow_nonneg (sin_pos ht).le 3)]

end SmallCaps.Grid

