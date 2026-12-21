import ForkTilts
/-! Capacity at the required integral label totals, for arbitrary
individual leaf rewards. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}

open Stable

omit [DecidableEq I] in
theorem degreeLog (h : quota tag z d) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    log (powers (residual tag z d) x) = ∑ i, frac (z i) * log (x (tag i)) := by
  rw [Assignment.logPowers hx,← sum_fiberwise univ tag (fun i => frac (z i) * log (x (tag i)))]
  refine sum_congr rfl fun j _ => ?_
  rw [residualVal h,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def earned (S : Finset ℝ) (w : ℝ → ℝ) (z : I → ℝ) (F : Finset (Fork I))
    (g : I → ℤ → ℝ) :=
  budget S w z F + Assignment.target (fun _ => two) (bern z) g

theorem capacity (hw : Cuts S w) (t : Tree univ F) (h : exactOn S w z univ F)
    (m : quota tag z d) (g : I → ℤ → ℝ) :
    cap (paths z univ F 0) (degree tag) (Assignment.reward bit g)
      (residual tag z d) (exp (earned S w z F g)) := by
  intro x hx
  let y := fun i => exp (gain g i) * x (tag i)
  have hy (i) : 0 < y i := mul_pos (exp_pos _) (hx _)
  have px : 0 < powers (residual tag z d) x := prod_pos fun i _ => pow_pos (hx i) _
  have py := (positive t z hy).1
  have a := lower hw t h (totalValue m) hy
  have e : form (paths z univ F 0) (degree tag) (Assignment.reward bit g) x =
      exp (base g) * eval z univ F y 0 := formEval (RingHom.id ℝ) tag z g x F
  rw [e,← log_le_log_iff (mul_pos (exp_pos _) px) (mul_pos (exp_pos _) py),
    log_mul (exp_pos _).ne' px.ne',log_mul (exp_pos _).ne' py.ne',log_exp,log_exp,
    earned,expGain,degreeLog m hx]
  have l (i) : log (y i) = gain g i + log (x (tag i)) := by
    rw [show y i = _ from rfl,log_mul (exp_pos _).ne' (hx _).ne',log_exp]
  simp only [l,mul_add,sum_add_distrib] at a
  linarith only [a]

end Mass.Hierarchy
