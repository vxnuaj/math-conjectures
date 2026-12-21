import SmallCaps.SwitchOrder

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def aStar (m : ℕ) := 1/((m:ℝ)+1)^2

theorem M_half (ho : Odd m) : 1/2 < M m := by
  have hv := (V_enclosure ho).1
  have hp := M_pos ho.pos
  change _ ≤ M m ^ 2 at hv
  have hx : 0 ≤ c₀^2 * (1/(m:ℝ)) := by positivity
  nlinarith only [hp,hv,hx,c_bounds.1]

theorem density_bound (ho : Odd m) (t : ℝ) : R m t ≤ exp (-(t^2)/2) := by
  have h1 : (2:ℝ) ≤ √(2*π) := le_sqrt_of_sq_le (by linarith only [Real.two_le_pi])
  rw [R,← E_mul]
  nth_rw 1 [← E_const m (exp (-(t^2)/2))]
  apply E_le
  intro x
  have h : 1 ≤ |walk x| := by rw [walk_eq]; exact block_gap (by simpa) _ _
  have he := pow_le_pow_left₀ zero_le_one h 2
  rw [sq_abs,one_pow] at he
  have hh : exp (-((t*walk x)^2)/2) ≤ exp (-(t^2)/2) := by
    rw [mul_pow]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)])
  rw [φ,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_left h1 (exp_pos (-(t^2)/2)).le]

theorem K_margin (ho : Odd m) (t : ℝ) :
    (M (m+2)*den m t)^2 - (t*(m*u m))^2 = (u (m+2))^2*((↑(m+2:ℕ):ℝ)-t^2) := by
  rw [mul_pow,den_sq,← show V (m+2) = M (m+2)^2 from rfl,V_formula,
    mul_comm (m:ℝ) (u m),← u_step ho]
  push_cast
  ring

theorem K_small (ho : Odd m) (ht : 0 < t) (hu : t ≤ √(↑(m+2:ℕ):ℝ))
    (hw : M (m+2) ≤ Kval m t) :
    (↑(m+2:ℕ):ℝ)-t^2 ≤ 4*(↑(m+2:ℕ):ℝ)*((m:ℝ)+1)*exp (-(t^2)/2) := by
  let d := den m t
  let A := M (m+2)*d
  let B := t*((m:ℝ)*u m)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have he := u_pos ho.pos
  have ha : 0 < A := mul_pos (M_pos (by omega)) (den_pos _ _)
  have hb : 0 < B := by unfold B; positivity
  have h0 : A-B ≤ exp (-(t^2)/2) := by
    rw [Kval,le_div_iff₀ (den_pos _ _)] at hw
    unfold A B d
    have hl : 0 ≤ t*loss m t := mul_nonneg ht.le (loss_pos ho t).le
    unfold loss at hl
    linarith only [hw,hl,density_bound ho t]
  have hd : d ≤ (m:ℝ)+1 := by
    apply (sq_le_sq₀ (den_pos _ _).le (by positivity)).mp
    rw [den_sq]
    have hh := pow_le_pow_left₀ ht.le hu 2
    rw [sq_sqrt (by positivity)] at hh
    push_cast at hh
    linarith only [mul_le_mul_of_nonneg_left hh hp.le]
  have h1 : A^2-B^2 = _ := K_margin ho t
  have h2 : 0 ≤ (↑(m+2:ℕ):ℝ)-t^2 := sub_nonneg.mpr
    ((pow_le_pow_left₀ ht.le hu 2).trans_eq (sq_sqrt (by positivity)))
  have h3 : B ≤ A := (sq_le_sq₀ hb.le ha.le).mp (by
    linarith only [h1,mul_nonneg (sq_nonneg (u (m+2))) h2])
  have h4 : (u (m+2))^2*((↑(m+2:ℕ):ℝ)-t^2) ≤ exp (-(t^2)/2) * (2*A) := by
    rw [← h1, sq_sub_sq,mul_comm (A+B)]
    exact mul_le_mul h0 (by linarith) (by positivity) (by positivity)
  have hn := M_pos (show 0 < m+2 by omega)
  have hh := M_half (odd_two ho)
  have hv : M (m+2)^2 = ↑(m+2:ℕ)*u (m+2)^2 := V_formula _
  have h5 : M (m+2)^2*((↑(m+2:ℕ):ℝ)-t^2) ≤
      (↑(m+2:ℕ):ℝ)*exp (-(t^2)/2)*(2*M (m+2)*((m:ℝ)+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*M (m+2) by positivity))
      (show (0:ℝ) ≤ ↑(m+2:ℕ)*exp (-(t^2)/2) by positivity))
    rw [hv]
    unfold A at h4
    linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (m+2))]
  apply le_of_mul_le_mul_left _ hn
  linarith only [h5,mul_le_mul_of_nonneg_right hh.le (mul_nonneg hn.le h2)]

theorem exp_quadratic_test (hx : 16 ≤ x) : 8*x^2 < exp (x/2) := by
  have he : (48:ℝ) ≤ exp 4 := by
    rw [show (4:ℝ) = ↑(4:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
  have hl : 3*x ≤ exp (x/4) := by
    have h := mul_le_mul he (add_one_le_exp (x/4-4)) (by linarith) (exp_pos _).le
    rw [← exp_add,show 4+(x/4-4) = x/4 by ring] at h
    linarith
  have hh := pow_le_pow_left₀ (by linarith) hl 2
  rw [← exp_nat_mul,show ↑(2:ℕ)*(x/4) = x/2 by ring] at hh
  linarith only [hh,sq_pos_of_pos (show 0 < x by linarith)]


theorem Roots.K_square (h : Roots m x y) (hm : 15 ≤ m) :
    (m:ℝ)+1 < x^2 ∧ x^2 < (↑(m+2:ℕ):ℝ) := by
  have hM : (15:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_,((Real.lt_sqrt h.positive.le).mp h.right)⟩
  by_contra! hh
  let z := √((m:ℝ)+1)
  have hz : 0 < z := by unfold z; positivity
  have he : z^2 = (m:ℝ)+1 := sq_sqrt (by positivity)
  have hw : M (m+2) ≤ Kval m z := h.K.ge.trans
    ((Kval_mono h.odd).monotoneOn h.positive.le hz.le (Real.le_sqrt_of_sq_le hh))
  have hu : z ≤ √(↑(m+2:ℕ):ℝ) := le_sqrt_of_sq_le (by rw [he]; push_cast; linarith)
  have ha := K_small h.odd hz hu hw
  rw [he,neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at ha
  push_cast at ha
  linarith only [ha,exp_quadratic_test (show (16:ℝ) ≤ m+1 by linarith),
    show 0 ≤ (m:ℝ)*((m:ℝ)+1) by positivity]

theorem Roots.K_close (h : Roots m x y) (hm : 15 ≤ m) :
    (↑(m+2:ℕ):ℝ)-x^2 ≤ 4*(↑(m+2:ℕ):ℝ)*((m:ℝ)+1)*exp (-((m:ℝ)+1)/2) := by
  apply (K_small h.odd h.positive h.right.le h.K.ge).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith only [(h.K_square hm).1])

theorem Roots.K_bracket (h : Roots m x y) (hm : 15 ≤ m) :
    aStar m < 1-m*(beta m x)^2 ∧
    1-m*(beta m x)^2 ≤ aStar m+8*exp (-((m:ℝ)+1)/2)/((m:ℝ)+1) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h.odd.pos
  have hd := den_pos m x
  obtain ⟨hl,hh⟩ := h.K_square hm
  push_cast at hh
  rw [beta_noise,aStar]
  constructor
  · apply one_div_lt_one_div_of_lt (by positivity)
    rw [den_sq]
    linarith only [mul_lt_mul_of_pos_left hh hp]
  have he := h.K_close hm
  push_cast at he
  have h1 : (m:ℝ)*(m+2) ≤ 2*(den m x)^2 := by
    rw [den_sq]
    linarith only [mul_lt_mul_of_pos_left hl hp,sq_nonneg (m:ℝ)]
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-((m:ℝ)+1)/2)).le
  field_simp
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (m:ℝ)+1 by positivity)
  rw [neg_div] at he h3
  linarith only [h3,mul_le_mul_of_nonneg_left he hp.le,den_sq m x]

end SmallCaps.Switch

