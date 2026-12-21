import Covering.TwoStars

/-! Divide a large integer demand between a smaller-alphabet cover and
the classes of a syndrome. The denominator for the first rounding is
the entire row capacity on the smaller alphabet. -/
noncomputable section
open Real
namespace Cube.Code
variable {m d l t u v A B R : ℕ}

lemma divide (ht : 0 < t) (h : t ≤ A*B) :
    ∃ u v, 0 < u ∧ u ≤ A ∧ v ≤ B ∧ t ≤ u*v ∧
      ((u=t ∧ v=1) ∨ (A ≤ 2*u ∧ (u*v)*A ≤ t*(A+2))) := by
  have p : ∃ v, t ≤ A*v := ⟨B,h⟩
  let v := Nat.find p
  have e : t ≤ A*v := Nat.find_spec p
  have vp : 0 < v := by
    by_contra! h0
    rw [show v=0 by omega,mul_zero] at e
    omega
  have q : ∃ u, t ≤ u*v := ⟨A,e⟩
  let u := Nat.find q
  have f : t ≤ u*v := Nat.find_spec q
  have up : 0 < u := by
    by_contra! h0
    rw [show u=0 by omega,zero_mul] at f
    omega
  refine ⟨u,v,up,Nat.find_min' q e,Nat.find_min' p h,f,?_⟩
  have he : A*(v-1) < t := lt_of_not_ge (Nat.find_min p (show v-1 < v by omega))
  have hf : (u-1)*v < t := lt_of_not_ge (Nat.find_min q (show u-1 < u by omega))
  rw [Nat.mul_sub,mul_one] at he
  rw [Nat.sub_mul,one_mul] at hf
  by_cases hv : v=1
  · left; rw [hv,mul_one] at hf f; omega
  right
  have ea : A*2 ≤ A*v := Nat.mul_le_mul_left _ (by omega)
  have h2 : A*v ≤ 2*t := by omega
  refine ⟨Nat.le_of_mul_le_mul_right (show A*v ≤ 2*u*v by
    rw [mul_assoc]; omega) vp,?_⟩
  calc
    _ ≤ (t+v)*A := Nat.mul_le_mul_right _ (by omega)
    _ = t*A+A*v := by ring
    _ ≤ t*A+2*t := by omega
    _ = _ := by ring

lemma relative (hr : 64 ≤ R) (hd : 16*R ≤ d)
    (ha : d^4 ≤ A) (hh : (u*v)*A ≤ t*(A+2)) :
    (u:ℝ)*v ≤ (1+2*err R)*t := by
  have hp : 0 < A := lt_of_lt_of_le (show 0 < d by omega)
    ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans ha)
  have rp : 0 < R := by omega
  have hr' : (R:ℝ) ≤ A := by
    exact_mod_cast (show R ≤ d by omega).trans
      ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans ha)
  have hx : (u:ℝ)*v*A ≤ t*(A+2:ℝ) := by exact_mod_cast hh
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp)
  apply hx.trans
  rw [mul_right_comm (1+_),mul_comm (t:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e : 1 ≤ err R*A := by
    rw [err,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
    exact hr'
  linarith

lemma capacity (hd : l < d) : d^4 ≤ number (d^4) d l :=
  (Nat.le_self_pow (Nat.sub_pos_of_lt hd).ne' _).trans
    (Nat.le_mul_of_pos_left _ (Nat.choose_pos hd.le))

lemma large_enough (hr : 64 ≤ R) (hd : 16*R ≤ d) (ha : d^4 ≤ 2*u) (hm : m ≤ d) :
    (R:ℝ)^2*Compress.loss (d^4) d m ≤ u := by
  have dp : 0 < d := by omega
  have he : 2*((R:ℝ)^2*(40*(d:ℝ)^2)) ≤ 2*u := by
    have x : (16:ℝ)*R ≤ d := by exact_mod_cast hd
    have y := pow_le_pow_left₀ (by positivity) x 2
    have w : (d:ℝ)^4 ≤ 2*u := by exact_mod_cast ha
    nlinarith only [w,mul_le_mul_of_nonneg_right y (sq_nonneg (d:ℝ)),sq_nonneg ((R:ℝ)*d)]
  have hl : log ((d:ℝ)*(↑(d^4:ℕ):ℝ)) ≤ 5*d := by
    rw [Nat.cast_pow,← pow_succ',log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by positivity : 0 < (d:ℝ))]
  have h : Compress.loss (d^4) d m ≤ 40*(d:ℝ)^2 := by
    unfold Compress.loss
    calc
      _ ≤ 8*(m:ℝ)*(5*d) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ 8*(d:ℝ)*(5*d) := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by linarith)

end Cube.Code
