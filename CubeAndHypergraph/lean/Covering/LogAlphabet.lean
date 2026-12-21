import Covering.Interpolate
import Covering.TwoStars

/-! Replace the alphabet by its digit count for every demand when at
least two stars are available. -/
open Real Filter Topology
noncomputable section
namespace Cube.Compress
variable {n q d l t r z : ℕ}

def palette (d z : ℕ) := 16*d^2*z

lemma palette_log (hz : 2 ≤ z) (hd : 2 ≤ d) (m : ℕ) :
    loss (palette d z) d m ≤ 4*loss z d m := by
  have dp : 0 < d := by omega
  have zp : 0 < z := by omega
  have h : 16 ≤ d*z^3 :=
    (by decide : 16 ≤ 2*2^3).trans (Nat.mul_le_mul hd (Nat.pow_le_pow_left hz _))
  have h' : d*palette d z ≤ (d*z)^4 := by
    unfold palette
    exact (show d*(16*d^2*z) = 16*(d^3*z) by ring).le.trans
      ((Nat.mul_le_mul_right _ h).trans_eq (by ring))
  have hs : (d:ℝ)*palette d z ≤ ((d:ℝ)*z)^4 := by exact_mod_cast h'
  have e := log_le_log (by unfold palette; positivity) hs
  rw [log_pow] at e
  norm_num at e
  unfold loss
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 8*(m:ℝ))).trans_eq (by ring)

variable [NeZero q]

theorem reduce_log (hz : 2 ≤ z) (hl : 2 ≤ l) (hd : l < d) (hn : d ≤ n)
    (ht : 0 < t) (hu : t ≤ number q (d-2) (l-2)) :
    fee q (n-2) (d-2) (l-2) t ≤ 24336*((d-2:ℕ):ℝ)^6*z*t →
    fee q n d l t ≤ (√(t:ℝ)+√(4*loss z d (d-l)))^2 + 53*t/(d:ℝ)^2 := by
  intro bound
  have dp : 0 < d := by omega
  have hp : 0 < palette d z := by unfold palette; have : 0 < z := (by omega); positivity
  have hb : fee q (n-2) (d-2) (l-2) t ≤ 52*(d:ℝ)^2*(palette d z:ℝ)^2*t := by
    apply bound.trans
    have dz : 2*(z:ℝ) ≤ (z:ℝ)^2 := by
      have hh : (2:ℝ) ≤ z := by exact_mod_cast hz
      nlinarith
    calc
      _ ≤ 24336*(d:ℝ)^6*z*t := by gcongr; omega
      _ = 12168*(d:ℝ)^6*(2*z)*t := by ring
      _ ≤ 13312*(d:ℝ)^6*(z:ℝ)^2*t := by gcongr; norm_num
      _ = _ := by unfold palette; push_cast; ring
  apply (reduction hl hd hn ht hu hp hb).trans
  have := palette_log hz (hl.trans hd.le) (d-l)
  gcongr

end Cube.Compress
