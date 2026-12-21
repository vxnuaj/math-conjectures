import Repair.Support

/-! Fixing some coordinates costs at most the reciprocal mass of the fixed values. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem fixed_axis (i : I) (a : V i) (E : Rel V) :
    (w i).p a * (tensor w).mass (fun y => E (update y i a)) ≤ (tensor w).mass E := by
  conv_rhs => rw [Dist.mass, Dist.reset w i]
  apply (w i).single
  intro b
  exact (tensor w).mass_nn (fun y => E (update y i b))

theorem fixed_mass (t : Finset I) (x : Point V) (E : Rel V) :
    (∏ i ∈ t, (w i).p (x i)) * (tensor w).mass (fun y => E (redrawOn t y x)) ≤
      (tensor w).mass E := by
  induction t using Finset.induction_on generalizing E with
  | empty =>
    have e (y : Point V) : redrawOn ∅ y x = y := by funext j; simp [redrawOn]
    simp [e]
  | @insert i t hi ih =>
    have e (y : Point V) : redrawOn (insert i t) y x = update (redrawOn t y x) i (x i) := by
      funext j
      by_cases h : j = i
      · subst j; simp [redrawOn]
      simp [redrawOn,h]
    simp only [prod_insert hi, mul_assoc, e]
    exact (mul_le_mul_of_nonneg_left (ih (fun z => E (update z i (x i))))
      ((w i).nn _)).trans (fixed_axis w i (x i) E)

theorem fix_axes (s : Finset I) (L : ℝ) (hL : 1 ≤ L) (hg : grain w s L)
    (hw : ∀ i a, 0 < (w i).p a) (x : Point V) (E : Rel V) :
    (tensor w).mass (fun y => E (redrawOn s x y)) ≤ L * (tensor w).mass E := by
  have hmass := fixed_mass w (univ \ s) x E
  have e (y : Point V) : redrawOn (univ \ s) y x = redrawOn s x y := by
    funext i
    by_cases h : i ∈ s <;> simp [redrawOn,h]
  simp only [e] at hmass
  have g : 1 ≤ L * ∏ i ∈ univ \ s, (w i).p (x i) :=
    hg x (prod_pos (fun i _ => hw i _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass (zero_le_one.trans hL))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left ((tensor w).mass_nn _) g

end Ferrers.Stab
