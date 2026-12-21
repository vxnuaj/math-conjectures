import Covering.RareRound
import Covering.SingleCost

/-! The second component of a large alphabet provides a syndrome.
The alphabet in the descriptor is then polynomial in d. -/
noncomputable section
open Real
namespace Cube.Rare
open Compress
variable {q a k d b r l n t : ℕ}

lemma reduce_fee (hr : 64 ≤ r) (hd : 16*r ≤ d) (hq : 4 ≤ q) (hl : l ≤ 1) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q d l) (hc : t ≤ d^3) :
    ∃ a b, a < 4*d^6 ∧ b*q ≤ 2*r*d ∧ fee q n d l t ≤ (1+12*err r)*cost r a d b t := by
  haveI : NeZero q := ⟨by omega⟩
  have he := err_pos hr
  have he' := err_low hr
  have hd' : 0 < d := by omega
  have hld : l ≤ d := by omega
  by_cases h : q < 4*d^6
  · refine ⟨q,2*r*d/q,h,Nat.div_mul_le_self ..,?_⟩
    apply (fee_upper hld hn hu (ordinary (Fin n) hr hd hq hl ht hc)).trans
    rw [mul_div_cancel₀ _ (row_pos hd hr hl (by omega : 2 ≤ q)).ne']
    exact mul_le_mul_of_nonneg_right (by linarith) (cost_nonneg ..)
  obtain ⟨L,a,hL,ha,ha',hs,hk,hk'⟩ := split_alphabet hd' (le_of_not_gt h)
  have a2 : 2 ≤ a := (by omega : 2 ≤ d).trans
    ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans ha)
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero ((2:ℕ)^L) := ⟨by positivity⟩
  have ap := row_pos hd hr hl a2
  have he'' : a < 4*d^6 := ha'.trans_le (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right hd' (by decide)))
  refine ⟨a,0,he'',by simp,?_⟩
  have h1 := Code.adaptive (u:=t) (v:=1) (hld.trans hn) hk
    (injective (Fin n) hr hd ha hl ht hc)
    (fun f => Code.power hL hs f _ 2 (by decide)) (one_le_pow₀ (one_le_pow₀ (by decide)))
  rw [mul_one,Nat.cast_one,mul_one] at h1
  apply (fee_upper hld hn hu h1).trans
  have hx := cost_nonneg r a d 0 t
  have hp : (0:ℝ) < ((2^L:ℕ):ℝ) := by positivity
  have hu' := round hr hd ha (by positivity : 0 < 2^L) hk' l
  have h2 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (1+12*err r)*cost r a d 0 t by positivity)
  have h3 : 1+9*err r ≤ (1+12*err r)*(1-err r) := by nlinarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),← mul_div_assoc,div_le_iff₀ ap,
    mul_assoc _ _ (number a d l:ℝ),mul_comm _ (number a d l:ℝ)]
  apply le_trans _ h2
  linarith only [mul_le_mul_of_nonneg_right h3
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (number q d l)) hx)]

lemma log_bound (hd : 2 ≤ d) (ha : a < 4*d^6) :
    2+(logSize a d:ℝ) ≤ 40*log d := by
  have hp : 0 < d := by omega
  have h4 : 4*d^6 ≤ 2^(2+digits d*6) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)
  have hl : digits a ≤ 2+digits d*6 := by
    by_cases h : a=0
    · simp [h,digits]; omega
    exact Nat.log_lt_of_lt_pow h (ha.trans_le h4)
  have h2 : 2+logSize a d ≤ 10*digits d := by
    unfold logSize
    have := digits_ge hd
    omega
  have h2' : 2+(logSize a d:ℝ) ≤ 10*digits d := by exact_mod_cast h2
  have h3 : log 2 ≤ log d := log_le_log (by norm_num) (by exact_mod_cast hd)
  linarith only [h2',h3,Focus.digits_upper hd,mul_le_mul_of_nonneg_left
    (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) (Nat.cast_nonneg (α:=ℝ) (digits d))]

end Cube.Rare
