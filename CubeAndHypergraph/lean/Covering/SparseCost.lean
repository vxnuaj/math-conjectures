import Covering.BasicPrice

/-! A logarithmic overhead when two stars are available. -/
open Real Covers.Alter
noncomputable section
namespace Cube.Compress

variable {n d l q t v m : ℕ}

def loss (v d m : ℕ) : ℝ := 8*m*log ((d:ℝ)*v)

lemma loss_pos (hd : 2 ≤ d) (hv : 0 < v) (hm : 0 < m) : 0 < loss v d m := by
  have h : 1 < (d:ℝ)*v := by exact_mod_cast (lt_of_lt_of_le (show 1 < d by omega)
    (Nat.le_mul_of_pos_right _ hv))
  unfold loss
  have := log_pos h
  positivity

lemma residual (hd : 2 ≤ d) (hv : 0 < v) (hm : 0 < m) :
    (t:ℝ)*(((d*v)^6).choose m:ℝ)*exp (-loss v d m) ≤ (t:ℝ)/d^2 := by
  have dp : 0 < d := by omega
  have u : (((d*v)^6).choose m:ℝ)*(d:ℝ)^2 ≤ exp (loss v d m) := by
    have h : ((d*v)^6).choose m*d^2 ≤ (d*v)^(8*m) := by
      apply le_trans (Nat.mul_le_mul (Nat.choose_le_pow ..)
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right d hv) 2))
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by positivity) (by omega)
    unfold loss
    rw [show (8:ℝ)*m = ((8*m:ℕ):ℝ) by push_cast; rfl,← log_pow,exp_log (by positivity)]
    exact_mod_cast h
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

lemma backup_small {A : ℝ} (hd : 2 ≤ d) (hv : 0 < v)
    (hb : A ≤ 52*(d:ℝ)^2*(v:ℝ)^2*t) :
    (d.choose 2:ℝ)/((d*v)^6:ℕ)*A ≤ 52*t/(d:ℝ)^2 := by
  have dp : 0 < d := by omega
  have vp : (1:ℝ) ≤ v := by exact_mod_cast hv
  have u : (d.choose 2:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow ..
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right u (by positivity)) (by positivity))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) vp) (Nat.cast_nonneg (α := ℝ) t)]

variable [NeZero q]

theorem reduction (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2)) (hv : 0 < v)
    (hb : fee q (n-2) (d-2) (l-2) t ≤ 52*(d:ℝ)^2*(v:ℝ)^2*t) :
    fee q n d l t ≤ (√(t:ℝ)+√(loss v d (d-l)))^2 + 53*t/(d:ℝ)^2 := by
  have dp := hl.trans hd.le
  have mp : 0 < d-l := by omega
  have h := compress hl hd.le hn ht hu (show 0 < (d*v)^6 by have : 0 < d := (by omega); positivity)
    (loss_pos dp hv mp)
  apply h.trans
  unfold price
  rw [add_assoc]
  apply add_le_add le_rfl
  apply (add_le_add (residual (t := t) dp hv mp) (backup_small dp hv hb)).trans
  exact le_of_eq (by ring)

theorem sparse (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2)) :
    fee q n d l t ≤ (√(t:ℝ)+√(loss q d (d-l)))^2 + 53*t/(d:ℝ)^2 := by
  apply reduction hl hd hn ht hu (by omega)
  apply (basic hq (by omega) (by omega) ht hu).trans
  rw [sq (q:ℝ),← mul_assoc _ (q:ℝ) (q:ℝ)]
  have he := digits_le hq
  gcongr
  omega

theorem one (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n) :
    fee q n d l 1 ≤ (1+√(loss (digits q) d (d-l)))^2 + 53/(d:ℝ)^2 := by
  have hv : 0 < digits q := Nat.succ_pos _
  have h : fee q (n-2) (d-2) (l-2) 1 ≤ 52*(d:ℝ)^2*(digits q:ℝ)^2*1 := by
    apply (one_price hq (by omega) (by omega) (by omega)).trans
    rw [mul_one]
    have e := Nat.le_self_pow (by decide : 2 ≠ 0) (digits q)
    gcongr
    · omega
    · exact_mod_cast e
  simpa only [Nat.cast_one,Real.sqrt_one,mul_one] using reduction hl hd hn
    (by decide : 0 < 1) (number_pos (by omega)) hv (by simpa using h)

end Cube.Compress
