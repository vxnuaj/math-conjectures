/- Incidence axioms and ordinary moves for the suffix geometry. -/
import Msverify.K3.Independent.RankLine

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {n : ℕ} {x y z : Fin n}

/-- `Q` distinguishes points, and `U` selects the ordered triples used as bases. -/
structure Rank (n : ℕ) where
  Q : Fin n → Fin n → Prop
  U : Fin n → Fin n → Fin n → Prop

namespace Rank
noncomputable section
open Classical

def pt (r : Rank n) (x : Fin n) := univ.filter fun y => ¬ r.Q x y
def ln (r : Rank n) (x y : Fin n) := univ.filter fun z => ¬ r.U x y z

@[simp] theorem mem_pt {r : Rank n} : y ∈ r.pt x ↔ ¬ r.Q x y := by simp [pt]
@[simp] theorem mem_ln {r : Rank n} : z ∈ r.ln x y ↔ ¬ r.U x y z := by simp [ln]

def Point (r : Rank n) (b : ℕ) (B : Finset (Fin n)) : Prop :=
  b < B.card ∧ ∃ x, B = r.pt x

def Line (r : Rank n) (D b : ℕ) (L : Finset (Fin n)) : Prop :=
  D+b < L.card ∧ ∃ x y, r.Q x y ∧ L = r.ln x y

/-- Parallelism is an equivalence, and augmentation is relative to a fixed first slot.
Only lines from pairs in distinct points are subject to the line bound. -/
structure Good (r : Rank n) (D : ℕ) : Prop where
  irrefl : ∀ x, ¬ r.Q x x
  sym : ∀ {x y}, r.Q x y → r.Q y x
  sep : ∀ {x y z}, r.Q x y → r.Q x z ∨ r.Q z y
  swap : ∀ {x y z}, r.U x y z → r.U y x z
  flip : ∀ {x y z}, r.U x y z → r.U x z y
  indep : ∀ {x y z}, r.U x y z → r.Q x y
  aug : ∀ {x y z w}, r.U x y z → r.Q x w → r.U x y w ∨ r.U x w z
  pcap : ∀ x, (r.pt x).card ≤ D
  lcap : ∀ {x y}, r.Q x y → (r.ln x y).card ≤ 2*D

def Label (r : Rank n) (D b : ℕ) (T : Pos n → Prop) (S : Events n) : Prop :=
  ∀ {x y z}, r.U x y z →
    Hit D b T S x y z ∨ Hit D b T S x z y ∨ Hit D b T S y z x

def At (r : Rank n) (F : Frame n) (D b : ℕ) (S : Events n) : Prop :=
  F.U S = r.U ∧ F.point S = r.Point b ∧ F.line S = r.Line D b

def Count (D : ℕ) (E : Finset (Fin n)) (x y z : Fin n) : Prop :=
  if E.card ≤ D then
    (x ∈ E → y ∉ E) ∧ (x ∈ E → z ∉ E) ∧ (y ∈ E → z ∉ E)
  else (x ∈ E ∨ y ∈ E ∨ z ∈ E) ∧ ¬(x ∈ E ∧ y ∈ E ∧ z ∈ E)

def Move (r : Rank n) (D : ℕ) (E : Finset (Fin n)) (x y z : Fin n) : Prop :=
  Count D E x y z ∧ ∃ i j k, Exchange E x i ∧ Exchange E y j ∧ Exchange E z k ∧ r.U i j k

/-- An incoming basis admits some ordinary move to a later basis. -/
def Advances (r' r : Rank n) (D : ℕ) (E : Finset (Fin n)) : Prop :=
  ∀ {x y z}, r'.U x y z → r.Move D E x y z

end
end Rank

structure Init (D b : ℕ) (T : Pos n → Prop) (r : Rank n) : Prop where
  good : r.Good D
  label : r.Label D b T []
  point : ∀ {F : Frame n}, r.At F D b [] → ∀ {B}, r.Point b B → PointCase D b T F B []
  line : ∀ {F : Frame n}, r.At F D b [] → ∀ {L}, r.Line D b L → LineCase D b T F L []

/-- A backward update from rank `r` after the event to `r'` before it.
Only the frame entries at the two neighboring boundaries matter. -/
structure Next (D b : ℕ) (E : Finset (Fin n)) (r r' : Rank n) : Prop where
  good : r'.Good D
  advances : r'.Advances r D E
  point : ∀ {T : Pos n → Prop} {F : Frame n} {S}, r.At F D b S → r'.At F D b (S ++ [E]) →
    ∀ {B}, r'.Point b B → PointCase D b T F B (S ++ [E])
  line : ∀ {T : Pos n → Prop} {F : Frame n} {S}, r.At F D b S → r'.At F D b (S ++ [E]) →
    ∀ {L}, r'.Line D b L → LineCase D b T F L (S ++ [E])

end Msverify.K3.LastEvent.Geo
