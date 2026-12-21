import Covering.Allowance
import Covering.CubeLimit

/-! One-hit cost, uniform even in the alphabet. -/
noncomputable section
open Real
namespace Cube.Focus

variable {r q d l n : ℕ}

def main (q d l : ℕ) : ℝ :=
  d * (log 2 * (d-((d-l:ℕ):ℝ)/q)+2*log q)

lemma digits_upper (hq : 2 ≤ q) : (digits q:ℝ)*log 2 ≤ log q + log 2 := by
  have le : (2:ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
  have e := log_le_log (by positivity) le
  rw [log_pow] at e
  unfold digits
  push_cast
  linarith

lemma leading_lower (hq : 2 ≤ q) (d l : ℕ) : d*(log 2*(d:ℝ)/2) ≤ main q d l := by
  have hr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have he : ((d-l:ℕ):ℝ)/q ≤ d/2 := by
    gcongr
    exact Nat.sub_le .. 
  have hl := log_natCast_nonneg q
  have ll : 0 < log 2 := log_pos (by norm_num)
  unfold main
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left he ll.le]

lemma lead_nn (hq : 2 ≤ q) (d l : ℕ) : 0 ≤ main q d l := by
  have ll : 0 < log 2 := log_pos (by norm_num)
  exact (show 0 ≤ d*(log 2*(d:ℝ)/2) by positivity).trans (leading_lower hq _ _)

lemma cost_leading (hr : 64 ≤ r) (hd : r^5 ≤ d) (hq : 2 ≤ q) (l : ℕ) :
    bill q d l r ≤ (1+16*err r)*main q d l := by
  have dp := dim_low hr hd
  have e : 1 ≤ (d:ℝ)*err r := by
    unfold err
    rw [mul_one_div,one_le_div (by exact_mod_cast (by omega : 0 < r))]
    exact_mod_cast dp
  have ll : 0 < log 2 := log_pos (by norm_num)
  have ep := err_pos hr
  have b := mul_le_mul_of_nonneg_left (leading_lower hq d l)
    (show 0 ≤ 16*err r by positivity)
  have c := mul_le_mul_of_nonneg_left e (show 0 ≤ d*log 2 by positivity)
  have u := mul_le_mul_of_nonneg_left (digits_upper hq) (Nat.cast_nonneg d)
  rw [add_mul,one_mul]
  apply le_trans _ (add_le_add_right b _)
  unfold bill load main
  linarith

theorem uniform_single {ε : ℝ} (he : 0 < ε) :
    ∃ D, ∀ {q d l n : ℕ}, 2 ≤ q → D ≤ d → l ≤ d → d ≤ n →
      (number q d l:ℝ)*density q n d l 1 ≤ (1+ε)*main q d l := by
  obtain ⟨r,hr,er⟩ := precision (show 0 < ε/4 by positivity)
  refine ⟨r^5,?_⟩
  intro q d l n hq hd hl hn
  haveI : NeZero q := ⟨by omega⟩
  have ep := err_pos hr
  have eu := err_low hr
  apply (single hr hd hq hl hn).trans
  apply (mul_le_mul_of_nonneg_left (cost_leading hr hd hq l) (by positivity :
    0 ≤ 1+20*err r)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (lead_nn hq d l)
  nlinarith [mul_le_mul_of_nonneg_right eu ep.le]

theorem binary_single {ε : ℝ} (he : 0 < ε) :
    ∃ D, ∀ {d n : ℕ}, D ≤ d → d ≤ n →
      (2:ℝ)^d*density 2 n d 0 1 ≤ (log 2/2+ε)*d^2 := by
  obtain ⟨D,hD⟩ := uniform_single (show 0 < ε/2 by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+ε/2)*4/ε)
  refine ⟨D+k,?_⟩
  intro d n hd hn
  have h := hD (q := 2) (d := d) (by decide) (by omega) (Nat.zero_le d) hn
  rw [num_zero,Nat.cast_pow,Nat.cast_ofNat] at h
  apply h.trans
  have ds : ↑k ≤ (d:ℝ) := by exact_mod_cast (show k ≤ d by omega)
  have logle : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have ll : 0 < log 2 := log_pos (by norm_num)
  rw [div_lt_iff₀ he] at hk
  unfold main
  rw [Nat.sub_zero,Nat.cast_ofNat]
  have hp : (1+ε/2)*(log 2/2) + ε/2 ≤ log 2/2+ε := by nlinarith
  have hq : (1+ε/2)*(2*log 2) ≤ ε/2*d := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d)]

end Cube.Focus
