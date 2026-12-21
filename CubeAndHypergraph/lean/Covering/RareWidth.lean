import Covering.RareSupply

/-! A short descriptor on every row, a long one paid for only at
points where the projection is dependent. -/
noncomputable section
namespace Cube.Rare
variable {q d b l t w r : ℕ}

def logSize (q d : ℕ) := digits q + digits d
def extra (q d : ℕ) := 8*logSize q d
def tailBits (q d : ℕ) := reserve q d + d
def spanLen (r b : ℕ) := r*(b+2)
def cost (r q d b t : ℕ) := (t:ℝ) + 2*(r:ℝ)^2*d*(b+2+(logSize q d:ℝ))

lemma width_small (hr : 64 ≤ r) (hl : l ≤ 1) (q d b : ℕ) :
    width q d (spanLen r b) (shortDim b l (extra q d)) + tailBits q d ≤
    2*r*d*(b+2+logSize q d) := by
  have h : spanLen r b + shortDim b l (extra q d) + digits q + digits q +
      (digits q + 2) ≤ 2*r*(b+2+logSize q d) := by
    unfold spanLen shortDim extra logSize
    nlinarith [Nat.mul_le_mul_left (b+2+digits q+digits d) hr]
  unfold width tailBits reserve
  linarith only [Nat.mul_le_mul_right d h]

lemma width_big (hr : 64 ≤ r) (hl : l ≤ 1) (q d b : ℕ) :
    width q d (spanLen r b) (shortDim b l (extra q d) + (d+tailBits q d)) + tailBits q d ≤
    2*r*d*(b+2+logSize q d)*(d+1) := by
  have h := width_small hr hl q d b
  have he : digits q + 3 ≤ 2*r*(b+2+logSize q d) := by
    unfold logSize
    nlinarith [Nat.mul_le_mul_left (b+2+digits q+digits d) hr]
  unfold width tailBits reserve at *
  linarith only [h,Nat.mul_le_mul_right (d^2) he]

lemma change_budget (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 2 ≤ q) :
    r^2*(factor q d)^2*(d+1) ≤ 2^(extra q d) := by
  have h : d*q ≤ 2^logSize q d := by
    rw [logSize,add_comm,pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have he : 32 ≤ d^3*q^6 := by
    exact (Nat.pow_le_pow_left (by omega : 4 ≤ d) 3 |>.trans
      (Nat.le_mul_of_pos_right _ (by positivity))).trans' (by norm_num)
  rw [extra,mul_comm 8,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left h 8)
  calc
    _ ≤ d^2*(4*d*q)^2*(2*d) := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (change_size (by omega) (by omega)) _))
      (by omega)
    _ = 32*(d^5*q^2) := by ring
    _ ≤ d^3*q^6*(d^5*q^2) := Nat.mul_le_mul_right _ he
    _ = _ := by ring

lemma pay (hr : 64 ≤ r) {a : ℕ} (ha : 1 ≤ a)
    (h : w + tailBits q d ≤ 2*r*d*(b+2+logSize q d)*a) (t : ℕ) :
    Idle.allowance w (tailBits q d) t (err r) ≤ (1+err r)*a*cost r q d b t := by
  have he := err_pos hr
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hc : (w:ℝ) + tailBits q d ≤ 2*r*d*(b+2+(logSize q d:ℝ))*a := by exact_mod_cast h
  rw [Idle.allowance,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold err cost
  rw [one_div,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc hr'.le,
    mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) t)]

end Cube.Rare
