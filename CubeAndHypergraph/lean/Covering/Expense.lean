import Covering.Economy

/-! The optimized allowance and the cost of specifying a central test. -/
noncomputable section
open Real
namespace Cube.Focus

variable {r d q l e R t : ℕ} {X Y V C F : ℝ}

lemma minimize (hx : 0 ≤ X) (hy : 0 < Y) (hf : 0 < F)
    (h : ∀ u : ℝ, 0 < u → V ≤ F*((1+u)*(X+Y/u))) :
    V ≤ F*(√X+√Y)^2 := by
  rcases hx.eq_or_lt with h0|hp
  · subst X
    rw [sqrt_zero,zero_add,sq_sqrt hy.le]
    by_contra! he
    let u := F*Y/(V-F*Y)+1
    have hlt := sub_pos.mpr he
    have up : 0 < u := by unfold u; positivity
    have e := h u up
    rw [zero_add,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ up] at e
    have z : u*(V-F*Y) = V := by
      rw [show u = F*Y/(V-F*Y)+1 by rfl,add_mul,one_mul,div_mul_cancel₀ _ hlt.ne']
      ring
    linarith
  have sx := sqrt_pos.2 hp
  have sy := sqrt_pos.2 hy
  apply (h (√Y/√X) (by positivity)).trans
  apply mul_le_mul_of_nonneg_left _ hf.le
  rw [div_div_eq_mul_div]
  apply le_of_eq
  have ex := sq_sqrt hx
  have ey := sq_sqrt hy.le
  generalize √X = x at sx ex ⊢
  generalize √Y = y at sy ey ⊢
  rw [← ex,← ey]
  field_simp

def load (q d l r : ℕ) : ℝ :=
  d - ((d-l:ℕ):ℝ)/q + 4*d*err r + 2*((digits q:ℝ)+1)

def bill (q d l r : ℕ) : ℝ := log 2 * d * load q d l r

lemma rad_cost (hr : 64 ≤ r) (hd : r^5 ≤ d) :
    ((2*length r d+radius r d+1:ℕ):ℝ) ≤ 4*d*err r := by
  have ha : radius r d*r^2 ≤ 2*d := length_high (dim_sq hr hd)
  have hp : 0 < r := by omega
  have hh : (2*length r d+radius r d+1)*r ≤ 4*d := by
    have a : length r d * r ≤ d + r := by
      rw [length,add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith [dim_sq hr hd,Nat.mul_le_mul_right r a,Nat.mul_le_mul_right d hr]
  rw [err,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

variable [NeZero q]

lemma price (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (hl : l ≤ d)
    (hc : 0 ≤ C) :
    entropy d (width q l (right q (d-l) (radius r d)) (length r d) (length r d))
      (reserve q d) C ≤ C * bill q d l r := by
  have h : 0 ≤ center q (d-l) := le_trans (by positivity) (bounds hq).1
  have hz := Nat.floor_le h
  have e := rad_cost hr hd
  let R := width q l (right q (d-l) (radius r d)) (length r d) (length r d)
  have u : (R:ℝ)+digits q+1 ≤ load q d l r := by
    change ((length r d+l+(⌊center q (d-l)⌋₊ + radius r d)+1+length r d+digits q:ℕ):ℝ)
      +digits q+1 ≤ _
    unfold load
    push_cast at e ⊢
    rw [exact_mean,Nat.cast_sub hl] at hz
    rw [Nat.cast_sub hl,exact_mean,Nat.cast_sub hl]
    simp only [div_eq_mul_inv] at hz ⊢
    linarith
  unfold entropy bill
  rw [mul_comm C]
  have hlog := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  apply mul_le_mul_of_nonneg_right _ hc
  change ((R*d+reserve q d:ℕ):ℝ)*log 2 ≤ _
  unfold reserve
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg d)) hlog]

end Cube.Focus
