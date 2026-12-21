import Covering.Allowance

/-! Central weights for vertices and edges. The main factors tend to
q^h when h letters are kept. -/
noncomputable section
open Real
namespace Cube.Focus
variable {q d l r b h : ℕ}

lemma weight_ratio {A : ℝ} (ha : 0 ≤ A) (hb : h ≤ b)
    (he : (d:ℝ)*(q-1:ℕ) ≤ A*(↑(b+1-h:ℕ):ℝ)) (j : ℕ) :
    weight q d h b j ≤ A^h := by
  unfold weight
  split
  next hj =>
    have hp : 0 < (j.choose h:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hb.trans hj))
    have ft : 0 < (h.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hi : (d:ℝ)*(q-1:ℕ) ≤ A*(↑(j+1-h:ℕ):ℝ) := he.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) ha)
    have u := Nat.descFactorial_le_pow d h
    have v := Nat.pow_sub_le_descFactorial j h
    rw [Nat.descFactorial_eq_factorial_mul_choose] at u v
    have e : (h.factorial:ℝ)*d.choose h ≤ (d:ℝ)^h := by exact_mod_cast u
    have a : (↑(j+1-h:ℕ):ℝ)^h ≤ (h.factorial:ℝ)*j.choose h := by exact_mod_cast v
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ ft
    rw [← mul_assoc,mul_left_comm (h.factorial:ℝ) (A^h)]
    apply le_trans (mul_le_mul_of_nonneg_right e (by positivity :
      0 ≤ ((q-1:ℕ):ℝ)^h))
    rw [← mul_pow]
    apply (pow_le_pow_left₀ (by positivity) hi h).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  positivity

lemma offset (hr : 64 ≤ r) (hd : r^5 ≤ d) :
    (5+radius r d)*r*4 ≤ d := by
  have rp : 0 < r := by omega
  have e : radius r d*r^2 ≤ 2*d := length_high (dim_sq hr hd)
  apply Nat.le_of_mul_le_mul_right _ rp
  nlinarith only [e,dim_sq hr hd,Nat.mul_le_mul_left d hr,Nat.zero_le d]

lemma balance_offset {B Z U : ℝ} (hr : 64 ≤ r)
    (hb : B-Z ≤ U) (he : 4*Z*r ≤ 2*B) (hz : 0 ≤ Z) :
    0 ≤ U ∧ B ≤ (1+err r)*U := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hrp : (0:ℝ) < r := by linarith
  have h1 : Z ≤ Z*r := le_mul_of_one_le_right hz hr'
  constructor
  · linarith
  rw [err]
  field_simp
  linarith only [he,h1,mul_le_mul_of_nonneg_right hb hrp.le,hb]

variable [NeZero q]

lemma central_ratio (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1) (ha : h ≤ 3) :
    let b := left q (d-l) (radius r d)
    h ≤ b ∧ ∀ j, weight q d h b j ≤ ((q:ℝ)*(1+err r))^h := by
  let b := left q (d-l) (radius r d)
  let B := center q d
  let Z := (5:ℝ) + radius r d
  have ld : l ≤ d := by have := dim_low hr hd; omega
  have a1 : (l:ℝ) ≤ 1 := by exact_mod_cast hl
  have a2 : (h:ℝ) ≤ 3 := by exact_mod_cast ha
  have a : (center q (d-l)) ≥ B-1 := by
    have hh : 0 ≤ (l:ℝ)/q := by positivity
    unfold B
    rw [exact_mean,exact_mean,Nat.cast_sub ld]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  have u : ⌊center q (d-l)⌋₊ ≤ b+radius r d := by unfold b left; omega
  have b1 : B-Z ≤ (b:ℝ)-h := by
    have e : (⌊center q (d-l)⌋₊:ℝ) ≤ (b:ℝ)+radius r d := by exact_mod_cast u
    unfold Z
    linarith [Nat.lt_floor_add_one (center q (d-l))]
  have b2 : 4*Z*r ≤ 2*B := by
    have e : Z*r*4 ≤ (d:ℝ) := by unfold Z; exact_mod_cast offset hr hd
    have h' : (d:ℝ)/2 ≤ B := (bounds hq).1
    linarith
  obtain ⟨ub,hb⟩ := balance_offset hr b1 b2 (by unfold Z; positivity)
  have hh : h ≤ b := Nat.cast_le.mp (sub_nonneg.mp ub)
  have ep := err_pos hr
  refine ⟨hh,weight_ratio (by positivity) hh ?_⟩
  have he : (b:ℝ)-h ≤ ↑(b+1-h:ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have be : B*q = (d:ℝ)*(q-1:ℕ) := by
    unfold B
    rw [exact_mean,Nat.cast_sub (by omega),Nat.cast_one]
    have : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
    field_simp
  rw [← be,mul_comm B,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))

end Cube.Focus
