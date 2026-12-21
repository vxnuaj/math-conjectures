import HeightProcedure
import ThreeRows
import DimensionCounts
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}


def heightLoss (h m : ℕ) : ℝ :=
  let q : ℝ := 2^h
  (q-1)/2 * log (2*(m+q)) + log ((h:ℝ)*m+1) + changes h * log (2*(h:ℝ)*m)

def heightFactor (h m : ℕ) : ℝ :=
  let q : ℝ := 2^h
  (2*(m+q))^((q-1)/2) * ((h:ℝ)*m+1) * (2*(h:ℝ)*m)^(changes h)

theorem expHeight (hh : 0 < h) (mp : 0 < m) :
    exp (heightLoss h m) = heightFactor h m := by
  unfold heightLoss heightFactor
  dsimp only
  rw [exp_add,exp_add,exp_log (by positivity),
    rpow_def_of_pos (by positivity),rpow_def_of_pos (by positivity)]
  rw [mul_comm _ (log _),mul_comm (changes h) (log _)]

theorem feeBound (n : ℕ) (E : ℝ) : fee n E ≤ log (n+1:ℝ) + E*log (2*n) := by
  rw [fee]
  split
  next e =>
    rw [e,zero_mul,add_zero]
    exact log_nonneg (by simp)
  exact le_rfl

theorem heightBound (h m : ℕ) : load h m + fee (h*m) (changes h) ≤ heightLoss h m := by
  have t := feeBound (h*m) (changes h)
  unfold heightLoss load Assignment.cost
  have a : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub a]
  push_cast at t ⊢
  rw [mul_assoc 2] 
  linarith only [t]

theorem changesBound (h : ℕ) : changes h ≤ 2*h*((2:ℝ)^h)^3 := by
  have sq : (1:ℝ) ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have hn : (h:ℝ)+1 ≤ (2:ℝ)^h := by
    exact_mod_cast Nat.lt_two_pow_self (n := h)
  rw [changes,mul_assoc (2*(h:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p := mul_le_mul (show (h:ℝ)-1 ≤ (2:ℝ)^h by linarith)
    (show (2:ℝ)^h-1 ≤ (2:ℝ)^h by linarith) (by linarith) (by positivity)
  exact p.trans (by rw [← pow_two]; exact pow_le_pow_right₀ sq (by decide))

theorem oldBound (hh : 0 < h) (mp : 0 < m) : heightLoss h m ≤ tableLoss h m := by
  unfold heightLoss tableLoss
  dsimp only
  have c : (1:ℝ) ≤ h*m := by exact_mod_cast Nat.mul_pos hh mp
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (changesBound h)
    (log_nonneg (by nlinarith)))

variable {l u : Vec (h*m)} {b : Vec (h+m)} {p : Vec (h*m) → ℝ}

theorem heightBalance (hh : 0 < h) (mp : 0 < m) (hp : OnSet (Icc l u) p)
    (hm : meanOutput (marginMatrix h m) (Icc l u) p b) :
    balanceAt (marginMatrix h m) (Icc l u) b p (heightLoss h m) :=
  balanceMono (balance hh mp (heightProcedure hh mp) hp hm) (heightBound h m)

theorem original : TableTarget := by
  intro h m hh mp l u b p hp hm
  refine ⟨balanceMono (heightBalance hh mp hp hm) (oldBound hh mp),?_⟩
  intro e
  subst h
  exact threeBalance mp hp hm
end Mass.Tables
