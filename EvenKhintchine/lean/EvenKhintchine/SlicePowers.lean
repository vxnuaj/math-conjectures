import EvenKhintchine.SliceMoments
import EvenKhintchine.SliceSingle
import EvenKhintchine.SlicePower

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

open Cube Lattice

def Normal {n : ℕ} (w : Fin n → ℝ) := sums w 1=1 ∧ sums w 2=1

def weighted {n : ℕ} (w : Fin n → ℝ) (k : ℝ) (j : ℕ) :=
  mixed (spike k) w (j+4)-2*mixed (spike k) w (j+2)+mixed (spike k) w j

variable {n : ℕ} {w : Fin n → ℝ}

theorem weighted_eq (w : Fin n → ℝ) (k : ℝ) (j : ℕ) :
    weighted w k j =
      avg (fun s => spike k (walk s)*(weight (value w s)*value w s^j)) := by
  simp only [weighted,mixed,← avg_mul,← avg_add,← avg_sub]
  apply avg_congr
  intro s
  rw [pow_add,pow_add,weight]
  ring

theorem weighted_nn (w : Fin n → ℝ) (k : ℝ) (j : ℕ) :
    0 ≤ weighted w k (2*j) := by
  rw [weighted_eq]
  apply avg_nn
  intro s
  unfold weight spike
  rw [pow_mul]
  split <;> positivity

theorem quadratic (hw : Normal w) (k : ℝ) :
    mixed (spike k) w 2=mass n k := by
  rw [mixed2 _ (spectrum n k),power2,hw.1,hw.2,coefficient_zero]
  ring

theorem skewness (hn : 6 ≤ n) (hw : Normal w) (k : ℝ) :
    mixed (spike k) w 3-mixed (spike k) w 1 =
      2*k*intensity n k*(1-sums w 3) := by
  rw [mixed3 _ (spectrum n k),mixed1 _ (spectrum n k),power3,power1,hw.1,hw.2]
  linear_combination 2*(1-sums w 3)*farCoeff3 hn k


end EK.Slice
