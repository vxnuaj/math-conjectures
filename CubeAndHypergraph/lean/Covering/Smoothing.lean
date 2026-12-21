import Covering.Uniform

/-! Transferring a Lipschitz bound to a soft exponential cutoff.
An additive constant in a distributional approximation is preserved. -/
open Finset Real
noncomputable section
namespace Covers.Law

variable {X : Type} [Fintype X] (P : Law X) (g : X → ℝ)

lemma soft_mono : Monotone (P.soft g) := by
  intro a b h
  apply P.mono
  intro x
  exact min_le_min le_rfl (exp_le_exp.mpr (by linarith))

theorem soft_step (a : ℝ) :
    2 * P.soft g a ≤ P.cdf g (a+1) + P.soft g (a+1) := by
  unfold soft cdf
  rw [← P.smul, ← P.add]
  apply P.mono
  intro x
  unfold step
  split
  next h =>
    rw [min_eq_left (one_le_exp_iff.mpr (show 0 ≤ a+1-g x by linarith))]
    linarith [min_le_left (1:ℝ) (exp (a-g x))]
  next h =>
    rw [zero_add, min_eq_right (exp_le_one_iff.mpr (show a+1-g x ≤ 0 by linarith)),
      show a+1-g x = (a-g x)+1 by ring, exp_add, mul_comm (exp _)]
    exact mul_le_mul (by linarith [add_one_le_exp 1]) (min_le_right ..)
      (le_min zero_le_one (exp_pos _).le) (exp_pos _).le

theorem smoothing (H : ℝ → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hc : ∀ a, P.cdf g a ≤ H a) (hl : ∀ a, H (a+1) ≤ H a + K) (a : ℝ) :
    P.soft g a ≤ H a + 2*K := by
  have h (n : ℕ) (x : ℝ) (hh : ∀ t, g t ≤ x + n) : P.soft g x ≤ H x + 2*K := by
    induction n generalizing x with
    | zero =>
      have hq : P.soft g x ≤ P.cdf g x := by
        apply P.mono
        intro t
        have ht : g t ≤ x := by simpa using hh t
        rw [step, if_pos ht]
        exact min_le_left ..
      linarith [hc x]
    | succ n ih =>
      have h' := ih (x+1) (fun t => by have ht := hh t; push_cast at ht; linarith)
      linarith [hc (x+1), P.soft_step g x, hl x]
  have hu : ∃ B, ∀ x, g x ≤ B := by
    obtain ⟨B,h⟩ := (Set.finite_range g).bddAbove
    exact ⟨B,fun x => h (Set.mem_range_self x)⟩
  obtain ⟨B,hB⟩ := hu
  obtain ⟨n,hn⟩ := exists_nat_gt (B-a)
  exact h n a fun t => by linarith [hB t]

theorem cdf_tails {r m v : ℝ} (hr : 0 < r) (hv : P.avg (fun x => (g x - m)^2) = v) :
    P.cdf g (m-r) ≤ v / r^2 ∧ 1 - v / r^2 ≤ P.cdf g (m+r) := by
  let f := fun x => (g x - m)^2 / r^2
  have hf : P.avg f = v/r^2 := by unfold f; rw [P.div, hv]
  rw [← hf]
  constructor
  · apply mono
    intro x
    unfold step f
    split
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    positivity
  rw [← P.const 1, ← P.sub]
  apply mono
  intro x
  unfold f step
  split
  · exact sub_le_self _ (by positivity)
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith
end Covers.Law
