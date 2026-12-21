import Covering.LogAlphabet

/-! A bound with an absolute constant at every step of the iteration. -/
noncomputable section
open Real
namespace Cube.Compress
variable {m n q d l t z i : ℕ}

def step : ℕ → ℕ → ℕ
  | 0, q => digits q
  | i+1, q => digits (step i q)

lemma step_ge (hq : 2 ≤ q) (i : ℕ) : 2 ≤ step i q := by
  induction i with
  | zero => exact digits_ge hq
  | succ i ih => exact digits_ge ih

lemma log_bound (hz : 2 ≤ z) : log z ≤ digits z := by
  have h : (z:ℝ) ≤ 2^digits z := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) z).le
  have zp : 0 < z := by omega
  have e := log_le_log (by positivity) h
  rw [log_pow] at e
  exact e.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

lemma coarse_loss (hd : 2 ≤ d) (hz : 2 ≤ z) (hm : m ≤ d) :
    4*loss z d m ≤ 64*(d:ℝ)^2*digits z := by
  have dp : 0 < d := by omega
  have zp : 0 < z := by omega
  have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have z1 : 1 ≤ (digits z:ℝ) := by exact_mod_cast (show 1 ≤ digits z from Nat.succ_pos _)
  have u : log ((d:ℝ)*z) ≤ 2*d*digits z := by
    rw [log_mul (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (Nat.cast_pos.mpr dp),log_bound hz,
      le_mul_of_one_le_right (Nat.cast_nonneg d) z1,
      le_mul_of_one_le_left (Nat.cast_nonneg (digits z)) d1]
  unfold loss
  calc
    _ ≤ 4*(8*d*(2*d*(digits z:ℝ))) := by gcongr; exact log_nonneg (one_le_mul_of_one_le_of_one_le d1 (by exact_mod_cast zp))
    _ = _ := by ring

lemma absorb (hd : 2 ≤ d) (hz : 2 ≤ z) (hm : 0 < m) (he : m ≤ d) (ht : 0 < t) :
    (√(t:ℝ)+√(4*loss z d m))^2 + 53*t/(d:ℝ)^2 ≤ 24336*(d:ℝ)^6*digits z*t := by
  have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have z1 : 1 ≤ (digits z:ℝ) := by exact_mod_cast (show 1 ≤ digits z from Nat.succ_pos _)
  have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have yp : 0 ≤ 4*loss z d m := by have := loss_pos hd (show 0 < z by omega) hm; positivity
  have e : (√(t:ℝ)+√(4*loss z d m))^2 ≤ 2*t+2*(4*loss z d m) := by
    nlinarith [sq_nonneg (√(t:ℝ)-√(4*loss z d m)),sq_sqrt yp,sq_sqrt (Nat.cast_nonneg (α:=ℝ) t)]
  have h := div_le_self (by positivity : 0 ≤ 53*(t:ℝ)) (one_le_pow₀ (n := 2) d1)
  have u : (t:ℝ) ≤ (d:ℝ)^6*digits z*t := le_mul_of_one_le_left (Nat.cast_nonneg _) 
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ d1) z1)
  have v : (d:ℝ)^2*digits z ≤ (d:ℝ)^6*digits z*t :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d1 (show 2 ≤ 6 by decide)) (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) t1)
  linarith [coarse_loss hd hz he]

variable [NeZero q]

lemma full_cost (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hu : t ≤ number q d l) (ht : number q (d-2) (l-2) < t) :
    fee q n d l t ≤ (d:ℝ)^2*t := by
  have h : number q d l ≤ d^2*t :=
    (Nat.le_mul_of_pos_right _ (Nat.choose_pos hl)).trans
      ((pair_count q d hl).le.trans (Nat.mul_le_mul (Nat.choose_le_pow ..) ht.le))
  apply (fee_upper hd.le hn hu (full _ hu)).trans
  rw [mul_one]
  exact_mod_cast h

theorem iterate_cost (hq : 2 ≤ q) (hi : 2*i ≤ l) (hd : l < d) (hn : d ≤ n) (ht : 0 < t)
    (hu : t ≤ number q d l) :
    fee q n d l t ≤ 24336*(d:ℝ)^6*step i q*t := by
  induction i generalizing n d l with
  | zero => exact Alphabet.interpolate hq hd hn ht hu
  | succ i ih =>
    have hl : 2 ≤ l := by omega
    rcases le_or_gt t (number q (d-2) (l-2)) with h|h
    · have b := ih (l:=l-2) (d:=d-2) (n:=n-2) (by omega) (by omega) (by omega) h
      exact (reduce_log (step_ge hq i) hl hd hn ht h b).trans
        (absorb (by omega) (step_ge hq i) (by omega) (Nat.sub_le ..) ht)
    apply (full_cost hl hd hn hu h).trans
    have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have z1 : 1 ≤ (step (i+1) q:ℝ) := by
      exact_mod_cast (show 1 ≤ step (i+1) q by have := step_ge hq (i+1); omega)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (pow_le_pow_right₀ d1 (by decide : 2 ≤ 6)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 24336)).trans
        (le_mul_of_one_le_right (by positivity) z1))

end Cube.Compress
