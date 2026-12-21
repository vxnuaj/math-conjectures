import ScaledSplit
noncomputable section
open Finset Matrix Real Filter
open scoped Matrix Topology
namespace Mass
variable {n r : ℕ}
namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u)
include h

theorem refinedStep (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    {a : Param n}
    (m : ∀ t, part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) a ≤
      part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) t) (d : Param n) :
    2 * -log (part A h.doubled (l+l) (u+u) (b+b) d) ≤
      -log (part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) a) +
        budget A p + r * log (4/3) / 2 :=
  Four.scaledBound h.doubleBox tu (h.doubleCentral hb) m (Four.expected h tu hb m) d

theorem iterateRefined (tu : A.IsTotallyUnimodular) (hb : Central A p b) (d : Param n)
    (k : ℕ) :
    (2:ℝ)^k * (-log (part A h.doubled (l+l) (u+u) (b+b) d) - budget A p - r * log 2 / 2 - r * log (4/3) / 2) ≤
      sizeTerm (l+l) (u+u) - budget A p + k * (n * log 2) := by
  induction k generalizing p l u b d with
  | zero =>
    have g := h.doubleBox.startingBound tu (h.doubleCentral hb) d
    change -log _ ≤ sizeTerm (l+l) (u+u) at g
    have e : 0 ≤ r * log 2 := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    have f : 0 ≤ r * log (4/3) := mul_nonneg (by positivity) (log_nonneg (by norm_num))
    rw [pow_zero,Nat.cast_zero]
    linarith
  | succ k ih =>
    obtain ⟨a,m⟩ := h.doubleBox.doubleBox.optimizer tu (h.doubleBox.doubleCentral (h.doubleCentral hb))
    have E := ih h.doubleBox (h.doubleCentral hb) a
    have H := h.doubleBudget tu
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left (show 2 * (-log (part A h.doubled (l+l) (u+u) (b+b) d) -
      budget A p - r * log 2 / 2 - r * log (4/3) / 2) ≤ -log (part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) a) -
        budget A h.doubled - r * log 2 / 2 - r * log (4/3) / 2 by
          linarith [h.refinedStep tu hb m d,H.2]) (by positivity : 0 ≤ (2:ℝ)^k)).trans ?_
    exact E.trans (by linarith [h.doubleBox.doubleSize,H.1])

theorem logRefined (tu : A.IsTotallyUnimodular) (hb : Central A p b) (d : Param n) :
    -log (part A h.doubled (l+l) (u+u) (b+b) d) ≤ budget A p + r * log 2 / 2 + r * log (4/3) / 2 := by
  have h0 : Tendsto (fun j : ℕ => 1 / (2:ℝ)^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)
  have h1 : Tendsto (fun j : ℕ => (j:ℝ) / 2^j) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have lim : Tendsto (fun j : ℕ => (sizeTerm (l+l) (u+u) - budget A p + j*(n*log 2)) / 2^j)
      atTop (𝓝 0) := by
    convert (h0.const_mul (sizeTerm (l+l) (u+u) - budget A p)).add (h1.mul_const (n * log 2)) using 1
    · funext j; ring
    · norm_num
  have z : -log (part A h.doubled (l+l) (u+u) (b+b) d) - budget A p - r * log 2 / 2 - r * log (4/3) / 2 ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards with k
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h.iterateRefined tu hb d k
  linarith

end SupportBox

def sharpCost (A : Mat r n) (p : Fin n → Law) :=
  (log (S A p).det + r * log constant)/2

theorem SupportBox.sharpLog {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) (hb : Central A p b) (d : Param n) :
    -log (part A p l u b d) ≤ sharpCost A p := by
  obtain ⟨a,m⟩ := h.doubleBox.optimizer tu (h.doubleCentral hb)
  have e := h.splitBound tu hb m d
  have f := h.logRefined tu hb a
  unfold SupportBox.budget at e f
  unfold sharpCost constant
  rw [log_mul (by positivity) (by positivity), log_sqrt (by norm_num),
    show 4 * π * exp 1 = 2*(2 * π * exp 1) by ring,log_mul (by norm_num) (by positivity)]
  rw [show (4/3:ℝ) = 2 * (2/3) by norm_num,log_mul (show (2:ℝ) ≠ 0 by norm_num) (by norm_num)] at f
  linarith
end Mass
