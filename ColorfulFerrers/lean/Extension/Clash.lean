import Extension.Binary
import Extension.Sampling
import Extension.Deficit
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}
variable (A B : Rel V)

omit [∀ i, DecidableEq (V i)] in
theorem excl (h : full w) (j : I) (u : Point V) :
    prob w (fun x y => exclusive A B j u (x j) (y j)) =
    diffSum w A B j u * diffSum w B A j u := by
  rw [cond w h j]
  unfold diffSum
  rw [sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases c : A (update u j a) ∧ ¬ B (update u j a)
  · by_cases d : B (update u j b) ∧ ¬ A (update u j b)
    · simp only [prob,exclusive,update_self,c.1,c.2,d.1,d.2,
        not_false_eq_true,and_self, ↓reduceIte,mul_one,← mul_sum,sum_wt w h]
    rw [if_neg d,mul_zero]
    have no : ¬exclusive A B j u a b := fun f => d f.2.2
    simp [prob,no]
  have no : ¬exclusive A B j u a b := fun f => c ⟨f.1,f.2.1⟩
  simp [prob,no,c]

def crossMass (s : Finset I) :=
  ∑ j ∈ s, ∑ u ∈ grid o (s.erase j), diffSum w A B j u * diffSum w B A j u

set_option maxHeartbeats 600000 in
theorem cross_bound (h : full w) (s : Finset I) :
    prob w (clash o s A B) ≤ 2 * crossMass w o A B s := by
  let E (j : I) (u : Point V) := fun x y : Point V =>
    exclusive A B j u (x j) (y j) ∨ exclusive B A j u (x j) (y j)
  refine (many w s (clash o s A B) (fun j x y => ∃ u ∈ grid o (s.erase j), E j u x y)
    (fun _ _ h => h)).trans ?_
  simp only [crossMass,mul_sum]
  refine sum_le_sum fun j _ =>
    (many w (grid o (s.erase j)) (fun x y => ∃ u ∈ grid o (s.erase j), E j u x y) (E j) (fun _ _ h => h)).trans (sum_le_sum fun u _ => ?_)
  apply (union_bound w (E j u) (fun x y => exclusive A B j u (x j) (y j))
    (fun x y => exclusive B A j u (x j) (y j)) (fun _ _ e => e)).trans
  rw [excl w A B h,excl w B A h]
  exact le_of_eq (by ring)

omit [Fintype I] [∀ i, DecidableEq (V i)] in
theorem line_le (j : I) (u : Point V) : lineMass w A j u ≤ 1 :=
  sub_le_self _ (sum_nonneg fun _ _ => by split <;> [exact (w.pos _ _).le;exact le_rfl])

omit [Fintype I] [∀ i, DecidableEq (V i)] in
theorem line_factor (j : I) (u : Point V) :
    lineMass w (fun x => A x ∨ B x) j u * lineMass w (fun x => A x ∧ B x) j u ≤
    lineMass w A j u * lineMass w B j u *
      Real.exp (-(diffSum w A B j u * diffSum w B A j u)) := by
  rw [line_saving]
  have l := mul_le_one₀ (line_le w A j u) (lm_nn w B j u) (line_le w B j u)
  have a := mul_nonneg (diff_nn w A B j u) (diff_nn w B A j u)
  have z := mul_nonneg (lm_nn w A j u) (lm_nn w B j u)
  linarith only [mul_le_mul_of_nonneg_right l a,
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(diffSum w A B j u * diffSum w B A j u))) z]

theorem joint (s : Finset I) :
    Hbox w o s (fun x => A x ∨ B x) * Hbox w o s (fun x => A x ∧ B x) ≤
    Hbox w o s A * Hbox w o s B * Real.exp (-crossMass w o A B s) := by
  simp only [Hbox,crossMass,←sum_neg_distrib,Real.exp_sum,←prod_mul_distrib]
  exact prod_le_prod (fun j _ => prod_nonneg fun u _ =>
      mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _))
    (fun j _ => prod_le_prod (fun u _ => mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _))
      (fun u _ => line_factor w A B j u))

end Ferrers.Stab
