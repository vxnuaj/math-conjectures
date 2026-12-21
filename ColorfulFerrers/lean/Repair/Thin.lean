import Repair.Average
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

open Dist

/-- In a nearly ordered line, few members of a set see little mass above them. -/
theorem line_thin {A : Type} [Fintype A] (w : Dist A) (r : A → A → Prop)
    (B : A → Prop) {t : ℝ} (ht : 0 < t)
    (h : ∀ x, B x → w.mass (fun y => B y ∧ r x y) ≤ t) :
    w.mass B ≤ 2*t + (w.times w).mass (fun z => ¬r z.1 z.2 ∧ ¬r z.2 z.1) / t := by
  let C := fun x y => B x ∧ B y ∧ r x y
  let u := w.mass B
  let l := (w.times w).mass (fun z => ¬r z.1 z.2 ∧ ¬r z.2 z.1)
  have le : (w.times w).mass (fun z => C z.1 z.2) ≤ t*u := by
    rw [times_mass,show t*u = _ from (w.scale B t).symm]
    apply w.mono
    intro x
    by_cases hx : B x
    · simpa only [C,hx,true_and,if_true] using h x hx
    simp [C,hx,Dist.mass]
  have rev : (w.times w).mass (fun z => C z.2 z.1) ≤ t*u := by
    rw [times_mass] at le ⊢
    unfold Dist.mass
    rw [Dist.swap];exact le
  have sq : u*u ≤ t*u + (t*u + l) := by
    unfold u
    rw [← rectangle]
    refine le_trans ?_ (add_le_add le (add_le_add rev le_rfl))
    refine le_trans (mass_add _ (R := fun z => C z.2 z.1 ∨ (¬r z.1 z.2 ∧ ¬r z.2 z.1))
      (Q := fun z => C z.1 z.2) ?_) (add_le_add le_rfl (mass_add _ (fun _ a => a)))
    intro z g;unfold C;tauto
  have ln : 0 ≤ l := mass_nn _ _
  by_cases e : u ≤ 2*t
  · exact e.trans (le_add_of_nonneg_right (div_nonneg ln ht.le))
  change u ≤ 2*t + l/t
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr (not_le.mp e).le) (show 0 ≤ u-t by linarith)]

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

def redrawOn (s : Finset I) (x y : Point V) : Point V :=
  fun i => if i ∈ s then y i else x i

def above (s : Finset I) (r : Point V → Point V → Prop) (P : Rel V) (x : Point V) :=
  (tensor w).mass fun y => P (redrawOn s x y) ∧ r x (redrawOn s x y)

theorem above_step (s : Finset I) (i : I) (hi : i ∉ s)
    (r : Point V → Point V → Prop) (tr : ∀ x y z, r x y → r y z → r x z)
    (P : Rel V) (x : Point V) (t : ℝ) :
    t * (w i).mass (fun a => t ≤ above w s r P (update x i a) ∧ r x (update x i a)) ≤
    above w (insert i s) r P x := by
  unfold above
  rw [← scale,Dist.mass,Dist.reset w i]
  apply (w i).mono
  intro a
  split
  · rename_i h
    apply h.1.trans
    apply (tensor w).mono
    intro y
    have e : redrawOn (insert i s) x (update y i a) = redrawOn s (update x i a) y := by
      funext j
      by_cases e : j = i
      · subst j;simp [redrawOn,hi]
      simp [redrawOn,e]
    rw [e]
    split_ifs with p q
    · exact le_rfl
    · exact (q ⟨p.1,tr _ _ _ h.2 p.2⟩).elim
    all_goals norm_num
  exact nonneg _ fun _ => by split <;> norm_num
end Ferrers.Stab
