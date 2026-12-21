import ForkObservations
/-! Conditional entropy and log weights at one split. No independence
between adjacent splits is required of the final law. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}

def blend (u : ℝ) (l : ℤ → ℝ) :=
  (1-frac u) * log (l 0) + frac u * log (l 1)

theorem avgLog (hw : OnSet S w) (l : ℤ → ℝ) {a : ℝ → ℤ} {u : ℝ}
    (h : ∀ s ∈ S, a s ∈ two) (e : ∑ s ∈ S, w s * (a s:ℝ) = frac u) :
    ∑ s ∈ S, w s * log (l (a s)) = blend u l := by
  have f (s) (hs : s ∈ S) : log (l (a s)) =
      log (l 0) + (a s:ℝ) * (log (l 1)-log (l 0)) := by
    rcases binary.mp (h s hs) with j|j <;> rw [j] <;> push_cast <;> ring
  rw [sum_congr rfl (fun s hs => congrArg (w s * ·) (f s hs))]
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,e,hw.norm,blend]
  ring

theorem posTwo {l : ℤ → ℝ} (h : 0 < l 0 ∧ 0 < l 1) (hb : b ∈ two) : 0 < l b := by
  rcases binary.mp hb with rfl|rfl
  · exact h.1
  exact h.2

theorem forkBound (hw : Cuts S w) {u v : ℝ} (a : accurate S w u)
    (b : accurate S w v) {l r : ℤ → ℝ}
    (hl : 0 < l 0 ∧ 0 < l 1) (hr : 0 < r 0 ∧ 0 < r 1) :
    Step.charge S w (observe u v) + blend v l + blend (u-v) r ≤
      blend u (merge (delta u v) l r) := by
  let C := choices (delta u v)
  let q := push S w (steps u v)
  let W := fun p : ℤ × ℤ => l p.1 * r p.2
  let f := into (delta u v)
  have hs (s) (h : s ∈ S) := mem_choices.mp (step_mem u v (hw.range s h))
  have hq : OnSet C q := pushOn hw.law fun s h _ => step_mem _ _ (hw.range s h)
  have hp (p) (h : p ∈ C) : 0 < W p := mul_pos (posTwo hl (mem_choices.mp h).1.1)
    (posTwo hr (mem_choices.mp h).1.2)
  obtain ⟨m,n,o⟩ := stepMean hw.law a b
  have g : ∑ p ∈ C, log (W p) * q p = blend v l + blend (u-v) r := by
    rw [sum_congr rfl (fun p (_ : p ∈ C) => mul_comm (log (W p)) (q p)),
      sumLaw hw.law hq rfl (fun p => log (W p))]
    rw [← avgLog hw.law l (fun s h => (hs s h).1.1) m,
      ← avgLog hw.law r (fun s h => (hs s h).1.2) n,← sum_add_distrib]
    refine sum_congr rfl fun s h => ?_
    rw [show W (steps u v s) = _ from rfl,log_mul (posTwo hl (hs s h).1.1).ne'
      (posTwo hr (hs s h).1.2).ne',mul_add]
  have i := condBound hq (pushLaw hq f) rfl hp
  rw [g,expect C q f (fun y => log (push C W f y)),
    sumLaw hw.law hq rfl (fun p => log (push C W f (f p)))] at i
  rw [stepEnt hw.law hq,add_assoc,← avgLog hw.law _ (fun s h => (hs s h).2) o]
  exact i

end Mass.Hierarchy
