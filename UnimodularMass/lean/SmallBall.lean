import TerminalBall
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} [Fintype α] {p : Fin m → α → ℝ} {X : Fin m → α → Param n}
  {t : ℝ}

def productLaw (p : Fin m → α → ℝ) (y : Fin m → α) := ∏ j, p j (y j)

def total (X : Fin m → α → Param n) (y : Fin m → α) := ∑ j, X j (y j)

def reward (p : Fin m → α → ℝ) (X : Fin m → α → Param n) (t : ℝ) (x : Param n) :=
  ∑ y, productLaw p y * terminal t (x + total X y)

theorem split (p : Fin (m+1) → α → ℝ) (X : Fin (m+1) → α → Param n) (t : ℝ) :
    reward p X t = fun x => ∑ i, p 0 i * reward (fun j => p (Fin.succ j))
      (fun j => X (Fin.succ j)) t (x + X 0 i) := by
  funext x
  rw [reward,← (Fin.consEquiv (fun _ : Fin (m+1) => α)).sum_comp
    (fun y => productLaw p y * terminal t (x + total X y)),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [reward,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [total,productLaw,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,add_assoc,mul_assoc]

theorem backward (hn : 0 < n) (ht : 0 ≤ t) (h : ∀ j, Draw univ (p j) (X j)) :
    controls m t (reward p X t) := by
  induction m with
  | zero =>
    have e : reward p X t = terminal t := by
      ext x
      simp [reward,total,productLaw]
    rw [e]
    exact terminalStep hn ht
  | succ m ih =>
    rw [split]
    exact step hn ht (h 0) (ih (p := fun j => p j.succ) (X := fun j => X j.succ)
      fun j => h j.succ)

theorem normalized (h : ∀ j, OnSet univ (p j)) : ∑ y, productLaw p y = 1 := by
  classical
  have e := prod_univ_sum (fun _ : Fin m => (univ : Finset α)) p
  rw [Fintype.piFinset_univ] at e
  simpa [productLaw,fun i => (h i).norm] using e.symm

theorem smallBall (hn : 0 < n) (h : ∀ j, Draw univ (p j) (X j)) :
    exp (-(bonus n m)) ≤
      ∑ y : Fin m → α with len (total X y) ≤ radiusSq n, productLaw p y := by
  let t := bonus n m
  let W := ∑ y : Fin m → α with len (total X y) ≤ radiusSq n, productLaw p y
  obtain ⟨ge,V,a,b,c,k⟩ := backward hn (bonusPos n m).le h
  have lo : 2 ≤ reward p X t 0 := by
    have e := exp_le_exp.mpr ((budget hn c).trans (k 0))
    rw [exp_log (zero_lt_one.trans_le (ge _))] at e
    exact (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]).trans e
  have up : reward p X t 0 ≤ 1 + exp t * W := by
    unfold reward W
    rw [← normalized (p := p) (fun j => (h j).law),sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have pos : 0 ≤ productLaw p y := prod_nonneg fun j _ => (h j).law.nn _
    rw [zero_add,terminal]
    split
    · rw [mul_comm]
      exact le_add_of_nonneg_left pos
    simp
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [mul_comm]
  change 1 ≤ exp t * W
  linarith
end Mass.Bridge
