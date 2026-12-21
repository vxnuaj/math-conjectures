import Covering.DemandSplit
import Covering.Iterated

/-! A common price for bounded and very large alphabets. -/
noncomputable section
open Real
namespace Cube.Code
open Compress
variable {n q d l t u v R z m : ℕ}

def gap (d m : ℕ) := 416*m*log d
def target (d m t : ℕ) := (√(t:ℝ)+√(gap d m))^2
def beginAt (R : ℕ) := max (16*R) (startDim R)

lemma target_ge (d m t : ℕ) : (t:ℝ) ≤ target d m t := by
  unfold target
  exact (sq_sqrt (Nat.cast_nonneg (α:=ℝ) t)).symm.le.trans
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _)) _)

lemma gap_upper (hd : 2 ≤ d) (hz : 0 < z) (he : z ≤ d^12) (m : ℕ) :
    4*loss z d m ≤ gap d m := by
  have dp : 0 < d := by omega
  have h : (d:ℝ)*z ≤ (d:ℝ)^13 := by
    rw [show (d:ℝ)^13 = d*(d:ℝ)^12 by ring]
    exact_mod_cast Nat.mul_le_mul_left d he
  have e := log_le_log (by positivity) h
  rw [log_pow] at e
  norm_num at e
  unfold loss gap
  linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m)]

lemma small_price (hr : 64 ≤ R) (hd : 16*R ≤ d) {Y : ℝ} (hy : Y ≤ gap d m) :
    (√(t:ℝ)+√Y)^2 + 53*t/(d:ℝ)^2 ≤ (1+err R)*target d m t := by
  have rp : 0 < R := by omega
  have dp : 0 < d := by omega
  have ep := err_pos hr
  have h : 53*(t:ℝ)/d^2 ≤ err R*t := by
    have e : (53:ℝ)*R ≤ d^2 := by exact_mod_cast (show 53*R ≤ d^2 by nlinarith)
    rw [err]
    field_simp
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg t)]
  rw [add_mul,one_mul]
  apply add_le_add _ (h.trans (mul_le_mul_of_nonneg_left (target_ge ..) ep.le))
  unfold target
  gcongr

lemma core (hr : 64 ≤ R) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : beginAt R ≤ d) (ht : 0 < t) (hu : t ≤ number (d^4) d l) :
    fee (d^4) n d l t ≤ (1+6*err R)*target d (d-l) t := by
  have dp : 0 < d := by omega
  have d1 : 2 ≤ d^4 := (hl.trans hd.le).trans (Nat.le_self_pow (by decide) _)
  haveI : NeZero (d^4) := ⟨by positivity⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hs
  have ep := err_pos hr
  have tp := (Nat.cast_nonneg t).trans (target_ge d (d-l) t)
  rcases le_or_gt t (number (d^4) (d-2) (l-2)) with h|h
  · apply (Compress.sparse d1 hl hd hn ht h).trans
    have e := gap_upper (hl.trans hd.le) (by positivity : 0 < d^4)
      (Nat.pow_le_pow_right dp (by decide : 4 ≤ 12)) (d-l)
    have := loss_pos (hl.trans hd.le) (by positivity : 0 < d^4) (show 0 < d-l by omega)
    apply (small_price hr h1 (show loss (d^4) d (d-l) ≤ gap d (d-l) by linarith)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) tp
  exact ((fee_le hd.le).mpr (above_cap hr d1 hl hd hn hu h2 h)).trans
    (mul_le_mul_of_nonneg_left (target_ge ..) (by positivity))

lemma core_split (hr : 64 ≤ R) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (hs : beginAt R ≤ d) (ht : 0 < t) (hup : 0 < u) (hu : u ≤ number (d^4) d l)
    (he : (u=t ∧ v=1) ∨ (number (d^4) d l ≤ 2*u ∧
      (u*v)*number (d^4) d l ≤ t*(number (d^4) d l+2))) :
    fee (d^4) n d l u*v ≤ (1+6*err R)*(1+2*err R)*target d (d-l) t := by
  have dp : 0 < d := by omega
  haveI : NeZero (d^4) := ⟨by positivity⟩
  have d1 : 2 ≤ d^4 := (hl.trans hd.le).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨h1,h2⟩ := max_le_iff.mp hs
  have ep := err_pos hr
  rcases he with ⟨rfl,rfl⟩|⟨ha,hb⟩
  · rw [Nat.cast_one,mul_one]
    apply (core hr hl hd hn hs ht hu).trans
    have tp := (Nat.cast_nonneg u).trans (target_ge d (d-l) u)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by linarith)) tp
  have h3 := large_enough hr h1 ((capacity hd).trans ha) (show d-l ≤ d by omega)
  have e := (Compress.finite hr d1 hl hd hn hup hu h2 h3).2
  rw [quotient,div_le_iff₀ (frac_pos hd.le hup),← fee_le hd.le] at e
  apply (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg v)).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (relative hr h1 (capacity hd) hb).trans
    (mul_le_mul_of_nonneg_left (target_ge ..) (by positivity))

end Cube.Code
