import HeightLoss
import BridgeMasks
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

def bridgeLoss (h m : ℕ) : ℝ :=
  Bridge.bonus h m + log ((h:ℝ)*m+1) + bridgeEdits h * log (2*(h:ℝ)*m)

def bridgeFactor (h m : ℕ) : ℝ :=
  exp 9 * (1+(m:ℝ)/(3*(h:ℝ)^2))^(36*h) * ((h:ℝ)*m+1) *
    (2*(h:ℝ)*m)^(6*h^2*(h-1))

theorem expBridge (hh : 0 < h) (mp : 0 < m) :
    exp (bridgeLoss h m) = bridgeFactor h m := by
  have a : 1 ≤ h := hh
  have b : 0 < 1+(m:ℝ)/(3*(h:ℝ)^2) := by positivity
  have c : 0 < 2*(h:ℝ)*m := by positivity
  unfold bridgeLoss bridgeFactor bridgeEdits Bridge.bonus Bridge.ridge
  rw [exp_add,exp_add,exp_add,exp_log (by positivity),
    ← exp_log (pow_pos b (36*h)),log_pow,← exp_log (pow_pos c (6*h^2*(h-1))),log_pow]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub a,Nat.cast_one]

theorem bridgeBound (h m : ℕ) :
    Bridge.bonus h m + fee (h*m) (bridgeEdits h) ≤ bridgeLoss h m := by
  have t := feeBound (h*m) (bridgeEdits h)
  unfold bridgeLoss
  push_cast at t
  rw [mul_assoc 2]
  linarith only [t]

theorem bridgeBalance (hh : 0 < h) (mp : 0 < m) {l u : Vec (h*m)} {b : Vec (h+m)}
    {p : Vec (h*m) → ℝ} (hp : OnSet (Icc l u) p)
    (hm : meanOutput (marginMatrix h m) (Icc l u) p b) :
    balanceAt (marginMatrix h m) (Icc l u) b p (bridgeLoss h m) :=
  balanceMono (balance hh mp (bridgeProcedure hh) hp hm) (bridgeBound h m)
end Mass.Tables
