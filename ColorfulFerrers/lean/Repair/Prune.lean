import Repair.Thin
import Repair.Events
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

theorem few_small (r : Point V → Point V → Prop) (re : ∀ x, r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) (P : Rel V) {t : ℝ} (ht : 0 < t)
    (s : Finset I) {b : ℝ} (hb : ∀ j, incoherent w r j ≤ b) :
    (tensor w).mass (fun x => P x ∧ above w s r P x < t^s.card) ≤
      (s.card : ℝ) * (2*t + b / t) := by
  induction s using Finset.induction_on with
  | empty =>
    have e (x y : Point V) : redrawOn ∅ x y = x := by funext i; simp [redrawOn]
    have a (x) (p : P x) : above w ∅ r P x = 1 := by
      simp only [above,Dist.mass,e,p,re,and_self,if_true,Dist.const]
    have f (x) : ¬(P x ∧ above w ∅ r P x < t^(∅ : Finset I).card) := by
      rintro ⟨u,v⟩
      simp [a x u] at v
    simp only [Dist.mass,f,if_false,Dist.const]
    simp
  | @insert i s hi ih =>
    let u := t^s.card
    have hu : 0 < u := pow_pos ht _
    let B : Rel V := fun x => P x ∧ u ≤ above w s r P x ∧
      above w (insert i s) r P x < t ^ (insert i s).card
    have sm (x : Point V) :
        (w i).mass (fun a => B (update x i a)) ≤ 2*t +
        ((w i).times (w i)).mass (fun z => ¬r (update x i z.1) (update x i z.2) ∧
          ¬r (update x i z.2) (update x i z.1)) / t := by
      apply line_thin _ (fun a b => r (update x i a) (update x i b)) _ ht
      intro a ha
      have h := above_step w s i hi r tr P (update x i a) u
      simp only [update_idem] at h
      apply le_of_mul_le_mul_left _ hu
      refine le_trans (mul_le_mul_of_nonneg_left ((w i).mass_mono ?_) hu.le) (h.trans ?_)
      · intro b hb
        exact ⟨hb.1.2.1,hb.2⟩
      simpa only [card_insert_of_notMem hi,pow_succ,u] using ha.2.2.le
    have bn : (tensor w).mass B ≤ 2*t + b/t := by
      rw [Dist.mass,Dist.redraw w i]
      apply ((tensor w).mono sm).trans
      rw [Dist.add,Dist.const]
      apply add_le_add le_rfl
      have eq (x) : ((w i).times (w i)).mass (fun z => ¬r (update x i z.1) (update x i z.2) ∧
          ¬r (update x i z.2) (update x i z.1)) / t =
          t⁻¹ * (w i).avg (fun a => (w i).mass fun b =>
          ¬r (update x i a) (update x i b) ∧ ¬r (update x i b) (update x i a)) := by
        rw [times_mass,div_eq_inv_mul]
      simp_rw [eq]
      rw [Dist.mul,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hb i) (inv_nonneg.mpr ht.le)
    refine le_trans ?_ (le_trans (add_le_add ih bn) ?_)
    · apply Dist.mass_add
      intro x h
      rcases lt_or_ge (above w s r P x) u with l|l
      · exact .inl ⟨h.1,l⟩
      exact .inr ⟨h.1,l,h.2⟩
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

end Ferrers.Stab
