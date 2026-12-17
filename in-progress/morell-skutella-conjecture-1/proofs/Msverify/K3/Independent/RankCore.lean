/- Interfaces for tracing an ordinary basis and its forbidden light label. -/
import Msverify.K3.Independent.RankSplice

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {D b n : ℕ} {S P : Events n} {T : Pos n → Prop}
  {E : Finset (Fin n)} {x y z x' y' z' : Fin n}

def Pass (D b : ℕ) (E : Finset (Fin n)) (x y z : Fin n) : Prop :=
  Fit D b E ![x,y,z]

theorem Pass.iff :
    Pass D b E x y z ↔
    |((if x ∈ E then (D:ℤ) else 0) + (if y ∈ E then (D:ℤ) else 0) +
        (if z ∈ E then (b:ℤ) else 0)) - (E.card:ℤ)| ≤ (D:ℤ) := fit_iff

theorem Pass.symm (h : Pass D b E x y z) : Pass D b E y x z := by
  rw [Pass.iff] at h ⊢
  rw [add_comm (if x ∈ E then (D:ℤ) else 0)] at h
  exact h

theorem Available.move (h : Available D b P x y z) (fit : Pass D b E x y z)
    (a : Exchange E x x') (c : Exchange E y y') (d : Exchange E z z') :
    Available D b (E::P) x' y' z' := by
  refine Run.step h fit ?_
  intro i
  fin_cases i
  · exact a
  · exact c
  exact d

theorem ends_step : Ends D b T (S ++ [E]) ![x,y,z] ↔
    Pass D b E x y z ∧ ∃ a c d, Exchange E x a ∧ Exchange E y c ∧ Exchange E z d ∧
      Ends D b T S ![a,c,d] := by
  simp only [Ends,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,
    List.nil_append,Finish]
  constructor
  · rintro ⟨f,g,m,r⟩
    refine ⟨f,g 0,g 1,g 2,m 0,m 1,m 2,?_⟩
    rwa [show ![g 0,g 1,g 2] = g by funext i; fin_cases i <;> rfl]
  rintro ⟨f,a,c,d,h,j,k,g⟩
  refine ⟨f,![a,c,d],?_,g⟩
  intro i
  fin_cases i
  · exact h
  · exact j
  exact k

theorem Hit.back (h : Hit D b T S x' y' z') (fit : Pass D b E x y z)
    (a : Exchange E x x') (c : Exchange E y y') (d : Exchange E z z') :
    Hit D b T (S ++ [E]) x y z := by
  rcases h with h|h
  · exact Or.inl (ends_step.mpr ⟨fit,_,_,_,a,c,d,h⟩)
  exact Or.inr (ends_step.mpr ⟨fit.symm,_,_,_,c,a,d,h⟩)

structure Frame (n : ℕ) where
  U : Events n → Fin n → Fin n → Fin n → Prop
  point : Events n → Finset (Fin n) → Prop
  line : Events n → Finset (Fin n) → Prop

def Short (D b : ℕ) (S : Events n) : Prop := ∀ E ∈ S, E.card ≤ D+b

variable {F : Frame n} {B : Finset (Fin n)}

inductive PointCase (D b : ℕ) (T : Pos n → Prop) (F : Frame n)
    (B : Finset (Fin n)) : Events n → Prop where
  | stop {S : Events n} (same : ∀ z ∈ B, ∀ k ∈ B, ∀ a ∉ B, ∀ o ∉ B,
      (Hit D b T S a o z → Hit D b T S a o k) ∧
      (Hit D b T S z o a → Hit D b T S k o a)) : PointCase D b T F B S
  | inside {S : Events n} {E : Finset (Fin n)} (sub : E ⊆ B) (later : F.point S B)
      (stay : ∀ z ∈ B, ∀ a ∉ B, ∀ o ∉ B, F.U (S ++ [E]) z a o → F.U S z a o) :
      PointCase D b T F B (S ++ [E])
  | outside {S : Events n} {E B' : Finset (Fin n)} (dis : Disjoint E B) (later : F.point S B')
      (ext : B ⊆ B') (sub : B' ⊆ B ∪ E) (out : ¬ E ⊆ B')
      (step : ∀ z ∈ B, ∀ a ∉ B, ∀ o ∉ B, F.U (S ++ [E]) z a o →
        (D < E.card → a ∈ E ∨ o ∈ E) ∧ (a ∈ E → o ∈ E → D < E.card) ∧
        ∃ i ∉ B', ∃ j ∉ B', Exchange E a i ∧ Exchange E o j ∧ F.U S z i j) :
      PointCase D b T F B (S ++ [E])
  | pivot {S : Events n} {C : Finset (Fin n)} (dis : Disjoint C B) (mid : D < C.card)
      (later : F.line S (B ∪ C)) (hi : (B ∪ C).card ≤ 2*D)
      (all : ∀ k ∈ B, ∀ c ∈ C, ∀ v ∉ B ∪ C, F.U (S ++ [C]) k c v)
      (step : ∀ z ∈ B, ∀ a ∉ B, ∀ o ∉ B, F.U (S ++ [C]) z a o →
        ((a ∈ C ∧ o ∉ C) ∨ (o ∈ C ∧ a ∉ C)) ∧
        ∃ i j, Exchange C a i ∧ Exchange C o j ∧ F.U S z i j) :
      PointCase D b T F B (S ++ [C])

structure PointRules (D b : ℕ) (T : Pos n → Prop) (F : Frame n) : Prop where
  label : ∀ {S}, Short D b S → ∀ {x y z}, F.U S x y z →
    Hit D b T S x y z ∨ Hit D b T S x z y ∨ Hit D b T S y z x
  bounds : ∀ {S}, Short D b S → ∀ {B}, F.point S B → b < B.card ∧ B.card ≤ D
  step : ∀ {S}, Short D b S → ∀ {B}, F.point S B → PointCase D b T F B S

end Msverify.K3.LastEvent
