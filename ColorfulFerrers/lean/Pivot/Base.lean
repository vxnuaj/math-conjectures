import Repair
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type}
abbrev Cell (X Y Z : Type) := X × Y × Z
abbrev Arr (X Y Z : Type) := Cell X Y Z → Prop

def Opp (P : Arr X Y Z) (p q : Cell X Y Z) : Prop :=
  P p ∧ P q ∧ ¬ P (p.1,p.2.1,q.2.2) ∧ ¬ P (p.1,q.2.1,p.2.2) ∧ ¬ P (p.1,q.2.1,q.2.2) ∧
    ¬ P (q.1,p.2.1,p.2.2) ∧ ¬ P (q.1,p.2.1,q.2.2) ∧ ¬ P (q.1,q.2.1,p.2.2)

def cut (P : Arr X Y Z) (p : Cell X Y Z) : Arr X Y Z := fun q => P q ∧ ¬ Opp P p q

structure Good (P : Arr X Y Z) : Prop where
  planeX : ∀ (x : X) (y b : Y) (z c : Z),
    P (x,y,z) → P (x,b,c) → ¬P (x,y,c) → ¬P (x,b,z) → False
  planeY : ∀ (y : Y) (x a : X) (z c : Z),
    P (x,y,z) → P (a,y,c) → ¬P (x,y,c) → ¬P (a,y,z) → False
  planeZ : ∀ (z : Z) (x a : X) (y b : Y),
    P (x,y,z) → P (a,b,z) → ¬P (x,b,z) → ¬P (a,y,z) → False
  dual : ∀ (x a : X) (y b : Y) (z c : Z), ¬P (x,y,z) → ¬P (a,b,c) →
    P (x,y,c) → P (x,b,z) → P (x,b,c) → P (a,y,z) → P (a,y,c) → P (a,b,z) → False

theorem symm {P : Arr X Y Z} {p q : Cell X Y Z} (h : Opp P p q) : Opp P q p := by
  rcases h with ⟨a,b,c,d,e,f,g,h⟩
  exact ⟨b,a,h,g,f,e,d,c⟩

def spin (p : Cell X Y Z) : Cell Y Z X := (p.2.1,p.2.2,p.1)
def turn (P : Arr X Y Z) : Arr Y Z X := fun p => P (spin (spin p))

theorem Good.turn {P : Arr X Y Z} (g : Good P) : Good (Pivot.turn P) := by
  constructor
  · intro y z c x a h k u v
    exact g.planeY y x a z c h k v u
  · intro z y b x a h k u v
    exact g.planeZ z x a y b h k v u
  · intro x y b z c h k u v
    exact g.planeX x y b z c h k u v
  · intro y b z c x a h k i j l m n o
    exact g.dual x a y b z c h k j m o i l n

variable [Fintype X] [Fintype Y] [Fintype Z]

def law (x : Dist X) (y : Dist Y) (z : Dist Z) : Dist (Cell X Y Z) := x.times (y.times z)

def energy (w : Dist (Cell X Y Z)) (P : Arr X Y Z) : ℝ := w.avg fun p => w.mass (Opp P p)
def wedges (w : Dist (Cell X Y Z)) (P : Arr X Y Z) : ℝ := w.avg fun p => (w.mass (Opp P p))^2
def cost (w : Dist (Cell X Y Z)) (P Q : Arr X Y Z) : ℝ :=
  w.mass (fun p => ¬ (P p ↔ Q p))
def gains (w : Dist (Cell X Y Z)) (P : Arr X Y Z) : ℝ :=
  w.avg fun p => w.avg fun q => w.mass fun r => Opp (cut P p) q r ∧ ¬Opp P q r

end Ferrers.Stab.Pivot
