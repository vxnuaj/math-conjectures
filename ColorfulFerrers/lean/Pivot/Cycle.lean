import Pivot.Base
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist
variable {X Y Z : Type}

/-- The induced cycle of nine positions in the coordinate order X, Y, Z. -/
def Nine (P : Arr X Y Z) (p q r : Cell X Y Z) : Prop :=
  P (p.1,p.2.1,p.2.2) ∧
  ¬P (p.1,p.2.1,q.2.2) ∧
  P (p.1,p.2.1,r.2.2) ∧
  ¬P (p.1,q.2.1,p.2.2) ∧
  ¬P (p.1,q.2.1,q.2.2) ∧
  ¬P (p.1,q.2.1,r.2.2) ∧
  ¬P (p.1,r.2.1,p.2.2) ∧
  ¬P (p.1,r.2.1,q.2.2) ∧
  P (p.1,r.2.1,r.2.2) ∧
  P (q.1,p.2.1,p.2.2) ∧
  ¬P (q.1,p.2.1,q.2.2) ∧
  ¬P (q.1,p.2.1,r.2.2) ∧
  P (q.1,q.2.1,p.2.2) ∧
  P (q.1,q.2.1,q.2.2) ∧
  ¬P (q.1,q.2.1,r.2.2) ∧
  ¬P (q.1,r.2.1,p.2.2) ∧
  ¬P (q.1,r.2.1,q.2.2) ∧
  ¬P (q.1,r.2.1,r.2.2) ∧
  ¬P (r.1,p.2.1,p.2.2) ∧
  ¬P (r.1,p.2.1,q.2.2) ∧
  ¬P (r.1,p.2.1,r.2.2) ∧
  ¬P (r.1,q.2.1,p.2.2) ∧
  P (r.1,q.2.1,q.2.2) ∧
  ¬P (r.1,q.2.1,r.2.2) ∧
  ¬P (r.1,r.2.1,p.2.2) ∧
  P (r.1,r.2.1,q.2.2) ∧
  P (r.1,r.2.1,r.2.2)

def Four (P : Arr X Y Z) (p u : Cell X Y Z) := ∃ v : Cell X Y Z,
  Nine P p (v.1,u.2.1,u.2.2) (u.1,v.2.1,v.2.2)

def Five (P : Arr X Y Z) (p u : Cell X Y Z) := ∃ v : Cell X Y Z,
  Nine P p (v.1,v.2.1,u.2.2) (u.1,u.2.1,v.2.2)

theorem cycle_next {P : Arr X Y Z} {p q r : Cell X Y Z} (g : Nine P p q r) :
    Nine P q r p := by
  rcases g with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩
  exact ⟨h13,h14,h12,h16,h17,h15,h10,h11,h9,h22,h23,h21,h25,h26,h24,h19,h20,h18,h4,h5,h3,h7,h8,h6,h1,h2,h0⟩

theorem cycle_turn {P : Arr X Y Z} {p q r : Cell X Y Z} (g : Nine P p q r) :
    Nine (turn P) (p.2.1,p.2.2,q.1) (q.2.1,q.2.2,r.1) (r.2.1,r.2.2,p.1) := by
  rcases g with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩
  exact ⟨h9,h18,h0,h10,h19,h1,h11,h20,h2,h12,h21,h3,h13,h22,h4,h14,h23,h5,h15,h24,h6,h16,h25,h7,h17,h26,h8⟩

variable [Fintype X] [Fintype Y] [Fintype Z]

def cycles (w : Dist (Cell X Y Z)) (P : Arr X Y Z) : ℝ :=
  w.avg fun p => w.avg fun q => w.mass (Nine P p q)

def mixed (w : Dist (Cell X Y Z)) (P : Arr X Y Z) : ℝ :=
  w.avg fun p => w.mass (Four P p) * w.mass (Five P p)

end Ferrers.Stab.Pivot
