import Pivot.Base

/-! The average change in the mass of opposite pairs after a cut. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (w : Dist (Cell X Y Z)) (P : Arr X Y Z)

/-- Charge a pair with first endpoint q whenever the cut removes q. -/
theorem cut_charge (p q : Cell X Y Z) :
    w.mass (Opp (cut P p) q) + (if Opp P p q then w.mass (Opp P q) else 0) ≤
      w.mass (Opp P q) + w.mass (fun r => Opp (cut P p) q r ∧ ¬Opp P q r) := by
  by_cases e : Opp P p q
  · have hn (r) : ¬ Opp (cut P p) q r := fun h => h.1.2 e
    have hz : w.mass (Opp (cut P p) q) = 0 := by simp [Dist.mass,hn]
    rw [hz,zero_add,if_pos e]
    exact le_add_of_nonneg_right (w.mass_nn _)
  rw [if_neg e,add_zero]
  exact w.mass_add fun r hr => by tauto

theorem wedge_charge :
    w.avg (fun p => w.avg fun q => if Opp P p q then w.mass (Opp P q) else 0) =
      wedges w P := by
  rw [w.swap w]
  apply w.congr
  intro q
  have e (p) : Opp P p q ↔ Opp P q p := ⟨Pivot.symm,Pivot.symm⟩
  simp_rw [e]
  rw [w.scale,sq]

theorem average_cut :
    w.avg (fun p => energy w (cut P p)) + wedges w P ≤ energy w P + gains w P := by
  rw [← wedge_charge, ← Dist.add, ← w.const (energy w P), gains, ← Dist.add]
  apply w.mono
  intro p
  rw [energy,energy,← Dist.add,← Dist.add]
  exact w.mono (cut_charge w P p)

/-- Exchange the two endpoints to express the mass of contacts with E. -/
theorem contacts (E : Arr X Y Z) :
    w.avg (fun p => w.mass (fun q => Opp P p q ∧ E q)) =
      w.avg (fun q => if E q then w.mass (Opp P q) else 0) := by
  unfold Dist.mass
  rw [w.swap w]
  apply w.congr
  intro q
  have e (p) : Opp P p q ↔ Opp P q p := ⟨Pivot.symm,Pivot.symm⟩
  by_cases hq : E q <;> simp [hq,e]

/-- Outside E every neighbor has mass at least t cubed. -/
theorem contact_bound (E : Arr X Y Z) (t : ℝ) (ht : 0 < t)
    (h : ∀ p q, Opp P p q → ¬ E q → t^3 ≤ w.mass (Opp P p)) :
    t^3 * energy w P ≤ wedges w P +
      t^3 * w.avg (fun q => if E q then w.mass (Opp P q) else 0) := by
  rw [← contacts, energy, wedges, ← Dist.mul, ← Dist.mul, ← Dist.add]
  apply w.mono
  intro p
  rcases le_or_gt (t^3) (w.mass (Opp P p)) with g|g
  · rw [sq]
    exact (mul_le_mul_of_nonneg_right g (w.mass_nn _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (w.mass_nn _)))
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact w.mass_mono fun q hq => ⟨hq,by_contra fun he => g.not_ge (h p q hq he)⟩

/-- A scaled Young inequality absorbs contacts in the exceptional set. -/
theorem small_contacts (E : Arr X Y Z) (t : ℝ) (he : w.mass E ≤ 6*t) :
    t^3 * w.avg (fun q => if E q then w.mass (Opp P q) else 0) ≤
      (7/2) * wedges w P + (t^6/14) * (6*t) := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity)))
  rw [wedges, ← w.scale, ← Dist.mul, ← Dist.mul, ← Dist.add]
  apply w.mono
  intro p
  by_cases ep : E p
  · rw [if_pos ep, if_pos ep]
    nlinarith only [sq_nonneg (7 * w.mass (Opp P p) - t^3)]
  rw [if_neg ep, if_neg ep, mul_zero, add_zero]
  positivity

theorem wedge_lower (t : ℝ) (ht : 0 < t) (he : t^4 = energy w P)
    (prune : ∃ E : Arr X Y Z, w.mass E ≤ 6*t ∧
      ∀ p q, Opp P p q → ¬ E q → t^3 ≤ w.mass (Opp P p)) :
    8 * t^7 ≤ 63 * wedges w P := by
  obtain ⟨E,hE,h⟩ := prune
  have h₁ := contact_bound w P E t ht h
  rw [← he] at h₁
  linarith only [h₁, small_contacts w P E t hE]

theorem cost_cut (p : Cell X Y Z) : cost w P (cut P p) = w.mass (Opp P p) := by
  unfold cost
  congr 1
  funext q
  exact propext ⟨fun h => by_contra (fun n => h ⟨fun hq => ⟨hq,n⟩,And.left⟩),
    fun h e => (e.mp h.2.1).2 h⟩

/-- A strict inequality excludes null cuts and gives a pivot for the induction. -/
theorem select_pivot (t : ℝ) (ht : 0 < t) (he : t^4 = energy w P)
    (loss : 8 * t^7 ≤ 63 * wedges w P) (new : 2 * gains w P ≤ wedges w P) :
    ∃ p, t^3 * cost w P (cut P p) < 16 * (energy w P - energy w (cut P p)) := by
  by_contra! h
  have ha : 16 * energy w P ≤
      w.avg fun p => t^3 * w.mass (Opp P p) + 16 * energy w (cut P p) := by
    rw [← w.const (16 * energy w P)]
    apply w.mono
    intro p
    have u := h p
    rw [cost_cut] at u
    linarith only [u]
  rw [Dist.add, Dist.mul, Dist.mul] at ha
  change 16 * energy w P ≤ t^3 * energy w P + _ at ha
  rw [show t^3 * energy w P = t^7 by rw [← he]; ring] at ha
  linarith only [loss,new,ha,average_cut w P,pow_pos ht 7]

end Ferrers.Stab.Pivot
