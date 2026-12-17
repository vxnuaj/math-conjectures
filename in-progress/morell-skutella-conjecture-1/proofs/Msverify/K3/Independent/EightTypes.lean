import Msverify.K3.Independent.ForwardTypes

namespace Msverify.K3.Eight

open Forward

def weight (E : Finset (Fin 8)) (i j k : Fin 8) : ℤ :=
  (if i ∈ E then 3 else 0) + (if j ∈ E then 3 else 0) + (if k ∈ E then 2 else 0)

/-- The newest event is the head of the list. Indices may repeat. -/
inductive Run : List (Finset (Fin 8)) → Fin 8 → Fin 8 → Fin 8 → Prop where
  | free (i j k : Fin 8) : Run [] i j k
  | step {L : List (Finset (Fin 8))} {E : Finset (Fin 8)} {i j k i' j' k' : Fin 8}
      (prior : Run L i j k)
      (fit : |weight E i j k - (E.card : ℤ)| < 3)
      (left : Exchange E i i') (right : Exchange E j j') (light : Exchange E k k') :
      Run (E :: L) i' j' k'

def Wins : Prop :=
  ∀ L : List (Finset (Fin 8)), ∃ i j k : Fin 8,
    i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 6 ∧ 6 ≤ k.val ∧ Run L i j k

end Msverify.K3.Eight
