/- The rank facts used from a suffix of small and middle events. -/
import Msverify.K3.Independent.RankCore

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ}

/-- A line that disappears at a small event A may leave an enlarged
point B. The surviving companion set is A minus B. -/
inductive LineCase (D b : ℕ) (T : Pos n → Prop) (F : Frame n)
    (L : Finset (Fin n)) : Events n → Prop where
  | stop {S : Events n}
      (light : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∉ L, F.U S x y z → Hit D b T S x y z) :
      LineCase D b T F L S
  | inside {S : Events n} {E : Finset (Fin n)} (sub : E ⊆ L) (later : F.line S L)
      (step : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∉ L, F.U (S ++ [E]) x y z →
        Pass D b E x y z ∧ ∃ i ∈ L, ∃ j ∈ L, Exchange E x i ∧ Exchange E y j ∧ F.U S i j z) :
      LineCase D b T F L (S ++ [E])
  | outside {S : Events n} {E L' : Finset (Fin n)} (dis : Disjoint E L) (later : F.line S L')
      (ext : L ⊆ L')
      (step : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∉ L, F.U (S ++ [E]) x y z →
        ∃ w ∉ L', Exchange E z w ∧ F.U S x y w) :
      LineCase D b T F L (S ++ [E])
  | split {S : Events n} {A B : Finset (Fin n)} (eq : L = A ∪ B)
      (sm : A.card ≤ D) (later : F.point S B)
      (step : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∉ L, F.U (S ++ [A]) x y z →
        ∃ u ∈ B, ∃ i ∈ A \ B, u ∉ A ∧ F.U S u i z ∧ ((x ∈ A ∧ y = u) ∨ (y ∈ A ∧ x = u))) :
      LineCase D b T F L (S ++ [A])

structure Rules (D b : ℕ) (T : Pos n → Prop) (F : Frame n) extends PointRules D b T F where
  start : ∀ {S}, Short D b S → ∀ {H : Finset (Fin n)}, D+b < H.card →
    (∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, F.U S x y z) ∨
    ∃ L, H ⊆ L ∧ F.line S L ∧ ∀ z ∈ L, ∀ w ∉ L, ∃ h ∈ H, F.U S h z w
  size : ∀ {S}, Short D b S → ∀ {L}, F.line S L → D+b < L.card ∧ L.card ≤ 2*D
  trace : ∀ {S}, Short D b S → ∀ {L}, F.line S L → LineCase D b T F L S

def Geometry (D b n : ℕ) : Prop :=
  ∀ T : Pos n → Prop, Target D b T → ∃ F, Rules D b T F

end Msverify.K3.LastEvent
