/- Fixed integral demand ratios with any finite number of labels. -/
import Msverify.K3.Independent.EightGraph

namespace Msverify.K3.Game

variable {k n : ℕ}

def Copies (t : Fin n → Fin k) (d : Fin k → ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun a => t a = i).card = d i

def weight (d : Fin k → ℕ) (E : Finset (Fin n)) (f : Fin k → Fin n) : ℤ :=
  ∑ i, if f i ∈ E then (d i : ℤ) else 0

inductive Run (d : Fin k → ℕ) (R : ℕ) :
    List (Finset (Fin n)) → (Fin k → Fin n) → Prop where
  | free (f : Fin k → Fin n) : Run d R [] f
  | step {L : List (Finset (Fin n))} {E : Finset (Fin n)} {f g : Fin k → Fin n}
      (prior : Run d R L f) (fit : |weight d E f - (E.card : ℤ)| < (R : ℤ))
      (move : ∀ i, Forward.Exchange E (f i) (g i)) : Run d R (E :: L) g

def Wins (t : Fin n → Fin k) (d : Fin k → ℕ) (R : ℕ) : Prop :=
  ∀ L : List (Finset (Fin n)), ∃ f, (∀ i, t (f i) = i) ∧ Run d R L f

end Msverify.K3.Game
