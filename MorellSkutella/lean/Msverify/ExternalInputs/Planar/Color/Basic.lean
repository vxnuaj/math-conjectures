/-
Local rotations, parity separation and path slots for the existence part
of Traub, Vargas Koch and Zenklusen, arXiv:2308.02651v1, §§3–4.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*}

/-- Strictly between, in either order. -/
def Between (a b x : ℕ) : Prop := min a b < x ∧ x < max a b

/-- A consecutive block of slots at v, with the given linearization of the rotation. -/
def Block (loc : S → V) (ord : S → ℕ) (v : V) (P : S → Prop) : Prop :=
  ∀ ⦃a b z⦄, P a → P b → loc z = v → Between (ord a) (ord b) (ord z) → P z

/-- Starting at b, toggle at each marked slot strictly earlier in this rotation. -/
def before [Fintype S] [DecidableEq V] (loc : S → V) (ord : S → ℕ)
    (b : V → ZMod 2) (c : S → ZMod 2) (z : S) : ZMod 2 :=
  b (loc z) + ∑ y with loc y = loc z ∧ ord y < ord z, c y

/-- Edge sides agree in opposite directions. A fixed point represents a stop slot. -/
def Plane [Fintype S] [DecidableEq V] (loc : S → V) (ord : S → ℕ) (mate : S → S) :
    Prop :=
  ∀ c : S → ZMod 2, (∀ z, c (mate z) = c z) →
    (∀ z, mate z = z → c z = 0) →
    (∀ v, ∑ z with loc z = v, c z = 0) →
    ∃ b : V → ZMod 2, ∀ z,
      before loc ord b c z = before loc ord b c (mate z) + c z

/-- A source-ordered family of paths on slots. Each visited vertex has a
departure slot (a stop at the destination) and, except at the source, an
arrival slot. Functions outside their stated domains are unrestricted. -/
structure Paths [LinearOrder J] (loc : S → V) (ord : S → ℕ) (mate : S → S)
    (s : V) (dest : J → V) where
  rank : V → ℕ
  tag : S → J
  vis : V → J → Prop
  inn : V → J → S
  out : V → J → S
  distinct : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y
  invol : Function.Involutive mate
  src : ∀ j, vis s j
  dst : ∀ j, vis (dest j) j
  ne : ∀ j, dest j ≠ s
  outLoc : ∀ ⦃v j⦄, vis v j → loc (out v j) = v
  outTag : ∀ ⦃v j⦄, vis v j → tag (out v j) = j
  inLoc : ∀ ⦃v j⦄, vis v j → v ≠ s → loc (inn v j) = v
  inTag : ∀ ⦃v j⦄, vis v j → v ≠ s → tag (inn v j) = j
  different : ∀ ⦃v j⦄, vis v j → v ≠ s → inn v j ≠ out v j
  cover : ∀ z, vis (loc z) (tag z) ∧
    (z = out (loc z) (tag z) ∨ (loc z ≠ s ∧ z = inn (loc z) (tag z)))
  stop : ∀ j, mate (out (dest j) j) = out (dest j) j
  next : ∀ ⦃v j⦄, vis v j → v ≠ dest j →
    let w := loc (mate (out v j))
    rank v < rank w ∧ vis w j ∧ w ≠ s ∧ mate (out v j) = inn w j
  prev : ∀ ⦃v j⦄, vis v j → v ≠ s →
    ∃ u, vis u j ∧ u ≠ dest j ∧ mate (out u j) = inn v j
  mono : StrictMono (fun j => ord (out s j))
  noncross : ∀ ⦃v i j⦄, v ≠ s → vis v i → vis v j → i ≠ j →
    (Between (ord (inn v i)) (ord (out v i)) (ord (inn v j)) ↔
     Between (ord (inn v i)) (ord (out v i)) (ord (out v j)))
  stops : ∀ v, Block loc ord v (fun z => ∃ j, dest j = v ∧ out v j = z)

/-- A group of outgoing slots in one consecutive block, all pointing to w. -/
def ArcBlock [LinearOrder J] {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)
    (v w : V) (U : Finset J) : Prop :=
  (∀ j ∈ U, P.vis v j ∧ v ≠ dest j ∧ loc (mate (P.out v j)) = w) ∧
  Block loc ord v (fun z => ∃ j ∈ U, P.out v j = z)

end Msverify.Planar.Color
