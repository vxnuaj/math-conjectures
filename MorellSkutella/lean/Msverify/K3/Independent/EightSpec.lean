import Msverify.K3.Independent.EightTypes

namespace Msverify.K3.Eight

abbrev Slot := Fin 8

def bit (r : ℕ) (i j k : Slot) : Prop :=
  r.testBit (64*i.val+8*j.val+k.val) = true

/-- A family of nonempty targets closed downwards under each event preimage
up to a bijection. The family itself need not contain all subsets. -/
def Stable (rs : List ℕ) : Prop :=
  (∀ r ∈ rs, ∃ i j k, bit r i j k) ∧
  ∀ r ∈ rs, ∀ E : Finset Slot, ∃ s ∈ rs, ∃ p : Slot ≃ Slot,
    ∀ i j k, bit s i j k → ∃ a b c, bit r a b c ∧
      |weight E a b c - (E.card : ℤ)| < 3 ∧
      Forward.Exchange E (p i) a ∧ Forward.Exchange E (p j) b ∧ Forward.Exchange E (p k) c

def Goal (r : ℕ) : Prop :=
  ∀ i j k, bit r i j k →
    ((i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 6) ∨
     (j.val < 3 ∧ 3 ≤ i.val ∧ i.val < 6)) ∧ 6 ≤ k.val

end Msverify.K3.Eight
