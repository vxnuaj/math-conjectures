/-
Parallel copies of slots, in reverse order at the other end of each edge.
Fibers need not be nonempty. Additional stop slots project to none.
-/
import Msverify.ExternalInputs.Planar.Color.Basic

namespace Msverify.Planar.Color

variable {V S T : Type*}

structure Lift (loc : S → V) (ord : S → ℕ) (mate : S → S)
    (loc' : T → V) (ord' : T → ℕ) (mate' : T → T) (proj : T → Option S) : Prop where
  invol : Function.Involutive mate
  free : ∀ a, mate a ≠ a
  distinct : ∀ ⦃a b⦄, loc a = loc b → ord a = ord b → a = b
  invol' : Function.Involutive mate'
  distinct' : ∀ ⦃x y⦄, loc' x = loc' y → ord' x = ord' y → x = y
  stop : ∀ ⦃x⦄, proj x = none → mate' x = x
  same : ∀ ⦃x a⦄, proj x = some a → loc' x = loc a
  paired : ∀ ⦃x a⦄, proj x = some a → proj (mate' x) = some (mate a)
  mono : ∀ ⦃x y a b⦄, proj x = some a → proj y = some b → loc a = loc b →
    ord a < ord b → ord' x < ord' y
  rev : ∀ ⦃x y a⦄, proj x = some a → proj y = some a →
    ord' x < ord' y → ord' (mate' y) < ord' (mate' x)

end Msverify.Planar.Color
