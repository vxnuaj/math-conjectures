import BlockCuts
import LawMaps
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β γ ι : Type} [DecidableEq β] [DecidableEq γ] {B : Finset α} {p : α → ℝ}

theorem condDecreases (hp : OnSet B p) (f : α → β) (g : α → γ) :
    ∑ a ∈ support B p f, push B p f a * H B (given B p f a) g ≤ H B p g := by
  have h := entropyConcave (suppLaw hp f) (v := fun a => push B (given B p f a) g)
    (fun a ha => pushLaw (givenLaw hp ha) g)
  rw [← mix_push,decompLaw hp] at h
  exact h

theorem givenNonzero {f : α → β} {a : β} {x : α} (h : given B p f a x ≠ 0) :
    p x ≠ 0 ∧ f x = a := by
  unfold given at h
  split at h
  next e =>
    exact ⟨fun n => h (by rw [n,zero_div]),e⟩
  exact False.elim (h rfl)

/-- Entropy subadditivity for a family of observations determining
the atom on its positive support. -/
theorem subadd (hp : OnSet B p) (f : α → β) (g : ι → α → γ) (J : Finset ι)
    (d : ∀ x ∈ B, p x ≠ 0 → ∀ y ∈ B, p y ≠ 0 → f x = f y →
      (∀ i ∈ J, g i x = g i y) → x = y) :
    Hfin B p ≤ H B p f + ∑ i ∈ J, H B p (g i) := by
  classical
  induction J using Finset.induction_on generalizing p with
  | empty =>
    rw [sum_empty,add_zero]
    exact (entInjective hp fun x hx nx y hy ny e => d x hx nx y hy ny e (by simp)).ge
  | @insert i J hi ih =>
    have v (a) (ha : a ∈ support B p (g i)) : Hfin B (given B p (g i) a) ≤
        H B (given B p (g i) a) f + ∑ j ∈ J, H B (given B p (g i) a) (g j) := by
      apply ih (givenLaw hp ha)
      intro x hx nx y hy ny e t
      refine d x hx (givenNonzero nx).1 y hy (givenNonzero ny).1 e ?_
      intro j hj
      rcases mem_insert.mp hj with rfl|m
      · exact (givenNonzero nx).2.trans (givenNonzero ny).2.symm
      exact t j m
    have b := sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (v a ha) ((suppLaw hp (g i)).nn a)
    simp only [mul_add,mul_sum,sum_add_distrib] at b
    rw [hGiven hp,sum_comm (t := J)] at b
    have c := b.trans (add_le_add (condDecreases hp (g i) f)
      (sum_le_sum fun j (_ : j ∈ J) => condDecreases hp (g i) (g j)))
    rw [sum_insert hi]
    linarith only [c]
end Mass.Info
