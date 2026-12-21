import Covering.PowerSteps
import Covering.Alphabet

/-! Vertex prices at an intermediate demand no greater than the alphabet. -/
noncomputable section
open Real
namespace Cube.Alphabet
open Compress
variable {a r k u q n : ℕ}

lemma normalized [NeZero q] [NeZero r] [NeZero k] (hn : a ≤ n)
    (hc : r*k ≤ q) (hd : q^a ≤ 3*(r*k)^a) (hu : u ≤ r^a) :
    fee q n a 0 u ≤ 3*fee r n a 0 u*fee k n a 0 1 := by
  have hr : u ≤ number r a 0 := by rwa [num_zero]
  have hk : 1 ≤ number k a 0 := number_pos (Nat.zero_le _)
  have hq : u ≤ number q a 0 := by
    rw [num_zero]
    exact hu.trans (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right r (NeZero.pos k)).trans hc) _)
  have h := product hc ((density_bound hn (Nat.zero_le a) hr).mp le_rfl)
    ((density_bound hn (Nat.zero_le a) hk).mp le_rfl)
  rw [mul_one] at h
  apply (fee_upper (Nat.zero_le a) hn hq h).trans
  have h1 := (show (0:ℝ) ≤ (u:ℝ)/number r a 0 by positivity).trans (density_ge hn (Nat.zero_le a) hr)
  have h2 := (show (0:ℝ) ≤ ((1:ℕ):ℝ)/number k a 0 by positivity).trans
    (density_ge hn (Nat.zero_le a) hk)
  simp only [fee,num_zero,Nat.cast_pow]
  have e : (q:ℝ)^a ≤ 3*((r:ℝ)*k)^a := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_right e (mul_nonneg h1 h2)).trans_eq (by ring)

lemma upper [NeZero r] (hn : a ≤ n) (hu : u ≤ r^a) : fee r n a 0 u ≤ (r:ℝ)^a := by
  have hh : u ≤ number r a 0 := by rwa [num_zero]
  simpa only [num_zero,Nat.cast_pow,mul_one] using fee_upper (Nat.zero_le a) hn hh (full _ hh)

lemma coarse [NeZero r] (ha : 0 < a) (hn : a ≤ n) (hp : (r-1)^a < u) (hu : u ≤ r^a) :
    fee r n a 0 u ≤ 52*(a:ℝ)^4*u := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have rp := NeZero.pos r
  have hs : 3 ≤ 52*(a:ℝ)^4 := by linarith [one_le_pow₀ (n := 4) h1]
  have hit (h : r^a ≤ 3*u) : fee r n a 0 u ≤ 52*(a:ℝ)^4*u :=
    (upper hn hu).trans ((show (r:ℝ)^a ≤ 3*u by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_right hs (by positivity)))
  by_cases hr : r ≤ 1
  · apply hit
    rw [show r = 1 by omega,one_pow]; omega
  by_cases he : a < r
  · apply hit
    have h := next_power ha (show a ≤ r-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    exact h.trans (Nat.mul_le_mul_left _ hp.le)
  apply (basic (by omega) ha hn (by omega) (show u ≤ number r a 0 by rwa [num_zero])).trans
  have hv : digits r ≤ a := (digits_le (by omega)).trans (by omega)
  calc
    _ ≤ 52*(a:ℝ)^2*a*a*u := by gcongr; omega
    _ = _ := by ring

lemma fine [NeZero k] (ha : 0 < a) (hn : a ≤ n) (hk : k ≤ q) :
    fee k n a 0 1 ≤ 52*(a:ℝ)^2*digits q := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have kp := NeZero.pos k
  by_cases hp : 2 ≤ k
  · apply (one_price hp ha (Nat.zero_le a) hn).trans
    have e : digits k ≤ digits q := Nat.succ_le_succ (Nat.log_mono_right hk)
    gcongr
  apply (upper hn (show 1 ≤ k^a from Nat.pow_pos kp)).trans
  have h : (1:ℝ) ≤ digits q := by exact_mod_cast (show 1 ≤ digits q from Nat.succ_pos _)
  rw [show k=1 by omega,Nat.cast_one,one_pow]
  exact one_le_mul_of_one_le_of_one_le (by linarith [one_le_pow₀ (n := 2) h1]) h

end Cube.Alphabet
