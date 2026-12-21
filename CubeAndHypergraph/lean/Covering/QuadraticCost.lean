import Covering.AnchorRatio
import Covering.QuadraticSize

/-! A normalized cost curve at quadratic demand. -/
open Real
noncomputable section
namespace Cube.Focus
variable {q n d l t r : ℕ} {T y : ℝ}

def coefficient (q l : ℕ) (y : ℝ) :=
  ((q:ℝ)*(1+y))^(3-l) * log 2 * (1-1/(q:ℝ)+5*y)
def curve (q l : ℕ) (y T : ℝ) :=
  (1+20*y)*(√T+√(coefficient q l y))^2

lemma price_norm (hr : 64 ≤ r) (hl : l ≤ 1) (hld : l ≤ d) (hq : 2 ≤ q)
    (hd : r*(2*digits q+3) ≤ d) :
    ((q:ℝ)*(1+err r))^(3-l)*bill q d l r ≤ coefficient q l (err r)*d^2 := by
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hl' : (l:ℝ) ≤ 1 := by exact_mod_cast hl
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have he : 2*(digits q:ℝ)+3 ≤ d * err r := by
    rw [err,mul_one_div,le_div_iff₀ rp,mul_comm]
    exact_mod_cast hd
  have h : load q d l r ≤ (1-1/(q:ℝ)+5*err r)*d := by
    have le := (div_le_self (Nat.cast_nonneg l) q1).trans hl'
    rw [load,Nat.cast_sub hld]
    simp only [div_eq_mul_inv] at le ⊢
    linarith
  have el : 0 < log 2 := log_pos (by norm_num)
  have ep := err_pos hr
  unfold coefficient bill
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ ((q:ℝ)*(1+err r))^(3-l)*log 2*d by positivity)
  linarith only [e]

lemma charge_norm (hd : 0 < d) (hy : 0 ≤ y) {X B D K : ℝ}
    (h : D ≤ (1+20*y)*(√X+√B)^2)
    (hx : X ≤ T*d^2) (hb : B ≤ K*d^2) :
    D/d^2 ≤ (1+20*y)*(√T+√K)^2 := by
  have d0 := Nat.cast_nonneg (α := ℝ) d
  rw [div_le_iff₀ (by positivity)]
  apply h.trans
  have e1 : √X ≤ √T*d := (sqrt_le_sqrt hx).trans_eq (by rw [sqrt_mul' _ (sq_nonneg _),sqrt_sq d0])
  have e2 : √B ≤ √K*d := (sqrt_le_sqrt hb).trans_eq (by rw [sqrt_mul' _ (sq_nonneg _),sqrt_sq d0])
  rw [mul_assoc,← mul_pow,add_mul (√T) (√K)]
  gcongr

variable [NeZero q]

theorem quadratic (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (hl : l ≤ 1)
    (hn : d ≤ n) (hu : t ≤ number q d l) (ht : (t:ℝ) ≤ T*d^2)
    (hz : r*(2*digits q+3) ≤ d)
    (hx : 216*r*((q:ℝ)*(1+err r))^(3-l)*T ≤ d) (hw : 400000*r*T ≤ d) :
    (number q d l:ℝ)*density q n d l t/d^2 ≤ curve q l (err r) ((t:ℝ)/d^2) := by
  have he := err_pos hr
  have dp : 0 < d := lt_of_lt_of_le (show 0 < r by omega) (dim_low hr hd)
  have ld : l ≤ d := by omega
  obtain ⟨hb,hj⟩ := central_ratio hr hd hq hl (show 3-l ≤ 3 by omega)
  have hc : 1 ≤ ((q:ℝ)*(1+err r))^(3-l) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ q by omega)) (by linarith))
  obtain ⟨hH,hC,hN⟩ := admissible hr hd hq hl ht (zero_le_one.trans hc) hx hw
  have h := allowance hr hd hq ld hn hu hb hc hj hH hC hN
  apply charge_norm dp he.le h _ (price_norm hr hl ld hq hz)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast Nat.sub_le t 1

end Cube.Focus
