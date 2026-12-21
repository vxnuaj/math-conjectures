import Covering.RareBound
import Covering.AdaptiveCode
import Covering.BasicPrice

/-! Rounding on the large alphabet. Use a binary extension field
with at least as many elements as the reduced alphabet. -/
noncomputable section
namespace Cube.Rare
variable {q a k d m r l n t : ℕ}

lemma split_alphabet (hd : 1 ≤ d) (hq : 4*d^6 ≤ q) :
    ∃ L a : ℕ, 0 < L ∧ d^3 ≤ a ∧ a < 2*d^3 ∧ a ≤ 2^L ∧
      a*2^L ≤ q ∧ q < (a+1)*2^L := by
  have hp : 0 < d^3 := by positivity
  let L := Nat.log 2 (q/d^3)
  have hh : 4*d^3 ≤ q/d^3 := by
    rw [Nat.le_div_iff_mul_le hp]
    exact le_trans (by ring_nf; exact le_rfl) hq
  have hl : 2^L ≤ q/d^3 := Nat.pow_log_le_self _ (by omega)
  have hu : q/d^3 < 2*2^L := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hk : 0 < 2^L := by positivity
  have hl' : 0 < L := by
    by_contra! h
    rw [show L = 0 by omega,pow_zero] at hu
    omega
  have he : q/2^L < 2*d^3 := by
    rw [Nat.div_lt_iff_lt_mul hk]
    rw [Nat.div_lt_iff_lt_mul hp] at hu
    exact hu.trans_eq (by ring)
  refine ⟨L,q/2^L,hl',?_,he,by omega,Nat.div_mul_le_self ..,?_⟩
  · rw [Nat.le_div_iff_mul_le hk,mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp hl
  rw [mul_comm]
  exact Nat.lt_mul_div_succ _ hk

lemma power_loss (hr : 64 ≤ r) (ha : 1 ≤ a) (hk : 0 < k)
    (hq : q < (a+1)*k) (hm : m*r ≤ a) :
    (1-err r)*(q:ℝ)^m ≤ ((a:ℝ)*k)^m := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have he : 1-err r ≤ 1+(m:ℝ)*(-(1:ℝ)/a) := by
    have hm' : (m:ℝ)*r ≤ a := by exact_mod_cast hm
    unfold err
    field_simp
    linarith
  have hs : -1 ≤ -(1:ℝ)/a := by rw [le_div_iff₀ hp]; linarith
  have h : (1+ -(1:ℝ)/a)*q ≤ (a:ℝ)*k := by
    have hq' : (q:ℝ) ≤ (a+1:ℝ)*k := by exact_mod_cast hq.le
    apply (mul_le_mul_of_nonneg_left hq' (by linarith : 0 ≤ 1+ -(1:ℝ)/a)).trans
    field_simp
    nlinarith
  apply (mul_le_mul_of_nonneg_right
    (he.trans (one_add_mul_le_pow (by linarith : -2 ≤ -(1:ℝ)/a) m)) (by positivity)).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h _

lemma round (hr : 64 ≤ r) (hd : 16*r ≤ d) (ha : d^3 ≤ a) (hk : 0 < k)
    (hq : q < (a+1)*k) (l : ℕ) :
    (1-err r)*number q d l ≤ (number a d l:ℝ)*(k:ℝ)^(d-l) := by
  have hp : 0 < d := by omega
  have hm : (d-l)*r ≤ a := by
    apply (Nat.mul_le_mul (Nat.sub_le d l) (by omega : r ≤ d)).trans
    rw [← sq]
    exact (Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans ha
  have he := power_loss hr (lt_of_lt_of_le (by positivity) ha) hk hq hm
  unfold number
  push_cast
  rw [mul_left_comm,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end Cube.Rare
