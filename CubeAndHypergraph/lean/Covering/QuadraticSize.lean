import Covering.Three

/-! Uniform lower bounds for the rows and anchor sets used at quadratic
demand. Vertices use level three and edges use level two. -/
noncomputable section
namespace Cube.Focus
variable {q d l : ℕ}

lemma big_rows (hd : 10 ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1) :
    d^5 ≤ 100000*number q d l := by
  have a : d ≤ 2*(d-l) := by omega
  have e : (d-l)^5 ≤ 5^5*number q d l := by
    apply (bin_lower (show 5 ≤ d-l by omega)).trans
    apply Nat.mul_le_mul_left
    exact (Nat.choose_le_two_pow ..).trans ((Nat.pow_le_pow_left hq _).trans
      (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))))
  apply (Nat.pow_le_pow_left a 5).trans
  rw [mul_pow]
  linarith

lemma many_anchors (hd : 10 ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1) :
    d^3 ≤ 216*size q d l (3-l) := by
  rw [size_all q (by omega)]
  have e : (q-1)^(3-l) ≥ 1 := Nat.pow_pos (by omega)
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ e))
  rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl
  · simp only [Nat.sub_zero,Nat.choose_zero_right,one_mul]
    linarith [bin_lower (show 3 ≤ d by omega)]
  rw [Nat.choose_one_right,show 3-1=2 by rfl]
  have b : d^2 ≤ 16*(d-1).choose 2 := by
    apply (Nat.pow_le_pow_left (show d ≤ 2*(d-1) by omega) 2).trans
    rw [mul_pow]
    linarith [bin_lower (show 2 ≤ d-1 by omega)]
  nlinarith [Nat.mul_le_mul_left d b]

variable {r t : ℕ} {T C : ℝ}

lemma admissible (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (ht : (t:ℝ) ≤ T*d^2) (hc : 0 ≤ C)
    (hx : 216*r*C*T ≤ d) (hu : 400000*r*T ≤ d) :
    0 < size q d l (3-l) ∧
    C*((t-1:ℕ):ℝ) ≤ err r*size q d l (3-l) ∧
    ((t-1:ℕ):ℝ)*(d+1:ℝ)^2 ≤ err r*number q d l := by
  have rp : 0 < r := by omega
  have d10 : 10 ≤ d := (show 10 ≤ r by omega).trans
    ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans hd)
  have dp : 0 < d := by omega
  have h : (d:ℝ)^3 ≤ 216*size q d l (3-l) := by exact_mod_cast many_anchors d10 hq hl
  have e : (d:ℝ)^5 ≤ 100000*number q d l := by exact_mod_cast big_rows d10 hq hl
  have u := (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le t 1)).trans ht
  have a : (0:ℝ) < d := Nat.cast_pos.mpr dp
  refine ⟨?_,?_,?_⟩
  · by_contra! h0
    have : (0:ℝ) < d^3 := by positivity
    have he : (size q d l (3-l):ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  · rw [err,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (r:ℝ)*C by positivity),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (d:ℝ)),h]
  rw [err,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have b : (d:ℝ)+1 ≤ 2*d := by
    have : (1:ℝ) ≤ d := by exact_mod_cast dp
    linarith
  have m : ((t-1:ℕ):ℝ)*(d+1:ℝ)^2*r ≤ T*d^2*(2*(d:ℝ))^2*r := by
    have h' := (Nat.cast_nonneg (t-1) (α := ℝ)).trans u
    gcongr
  apply m.trans
  linarith only [e,mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (d:ℝ)^4 by positivity)]

end Cube.Focus
