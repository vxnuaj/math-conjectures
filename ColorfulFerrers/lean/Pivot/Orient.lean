import Pivot.Cycle

/-! Average the six possible orientations of a newly formed opposite pair. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem avg_spin (x : Dist X) (y : Dist Y) (z : Dist Z) (f : Cell Y Z X → ℝ) :
    (law x y z).avg (fun p => f (spin p)) = (law y z x).avg f := by
  let e : Cell X Y Z ≃ Cell Y Z X :=
    ⟨spin,fun p => spin (spin p),fun _ => rfl,fun _ => rfl⟩
  unfold Dist.avg
  refine Fintype.sum_equiv e _ _ ?_
  intro p
  simp only [law,Dist.times,e,Equiv.coe_fn_mk,spin]
  ring

theorem mass_spin (x : Dist X) (y : Dist Y) (z : Dist Z) (P : Cell Y Z X → Prop) :
    (law x y z).mass (fun p => P (spin p)) = (law y z x).mass P :=
  avg_spin x y z (fun p => if P p then 1 else 0)

variable {A : Type} [Fintype A]

def triple (w : Dist A) (T : A → A → A → Prop) : ℝ :=
  w.avg fun p => w.avg fun q => w.mass (T p q)

theorem triple_swap (w : Dist A) (T : A → A → A → Prop) :
    triple w (fun p q r => T p r q) = triple w T := by
  apply w.congr
  intro p
  unfold Dist.mass
  rw [w.swap w]

theorem triple_spin (x : Dist X) (y : Dist Y) (z : Dist Z)
    (T : Cell Y Z X → Cell Y Z X → Cell Y Z X → Prop) :
    triple (law x y z) (fun p q r => T (spin p) (spin q) (spin r)) =
      triple (law y z x) T := by
  simp only [triple,mass_spin]
  rw [← avg_spin x y z (fun p => (law y z x).avg (fun q => (law y z x).mass (T p q)))]
  exact (law x y z).congr fun p => avg_spin x y z (fun q => (law y z x).mass (T (spin p) q))

theorem triple_union (w : Dist A) (T U V : A → A → A → Prop)
    (h : ∀ p q r, T p q r → U p q r ∨ V p q r) :
    triple w T ≤ triple w U + triple w V := by
  rw [triple,triple,triple,← Dist.add]
  apply w.mono
  intro p
  rw [← Dist.add]
  exact w.mono fun q => w.mass_add (h p q)

theorem triple_six (w : Dist A) (T U V W : A → A → A → Prop)
    (h : ∀ p q r, T p q r →
      U p q r ∨ U p r q ∨ V p q r ∨ V p r q ∨ W p q r ∨ W p r q) :
    triple w T ≤ 2 * (triple w U + triple w V + triple w W) := by
  let both := fun (F : A → A → A → Prop) p q r => F p q r ∨ F p r q
  have hb (F) : triple w (both F) ≤ 2 * triple w F := by
    rw [two_mul]
    have e := triple_union w (both F) F (fun p q r => F p r q) (fun _ _ _ g => g)
    rwa [triple_swap w F] at e
  rw [mul_add,mul_add]
  refine le_trans (triple_union w T (fun p q r => both U p q r ∨ both V p q r)
    (both W) ?_) (add_le_add ?_ (hb W))
  · intro p q r g
    specialize h p q r g
    unfold both
    tauto
  exact (triple_union w _ (both U) (both V) (fun _ _ _ g => g)).trans
    (add_le_add (hb U) (hb V))

theorem gains_bound (x : Dist X) (y : Dist Y) (z : Dist Z) (P : Arr X Y Z)
    (h : ∀ p q r, Opp (cut P p) q r → ¬Opp P q r →
      Nine P p q r ∨ Nine P p r q ∨
      Nine (turn P) (spin p) (spin q) (spin r) ∨
      Nine (turn P) (spin p) (spin r) (spin q) ∨
      Nine (turn (turn P)) (spin (spin p)) (spin (spin q)) (spin (spin r)) ∨
      Nine (turn (turn P)) (spin (spin p)) (spin (spin r)) (spin (spin q))) :
    gains (law x y z) P ≤ 2 * (cycles (law x y z) P +
      cycles (law y z x) (turn P) + cycles (law z x y) (turn (turn P))) := by
  have e := triple_six (law x y z)
    (fun p q r => Opp (cut P p) q r ∧ ¬Opp P q r) (Nine P)
    (fun p q r => Nine (turn P) (spin p) (spin q) (spin r))
    (fun p q r => Nine (turn (turn P)) (spin (spin p)) (spin (spin q)) (spin (spin r)))
    (fun p q r g => h p q r g.1 g.2)
  rw [triple_spin x y z (Nine (turn P)),
    triple_spin x y z (fun p q r => Nine (turn (turn P)) (spin p) (spin q) (spin r)),
    triple_spin y z x (Nine (turn (turn P)))] at e
  exact e

end Ferrers.Stab.Pivot
