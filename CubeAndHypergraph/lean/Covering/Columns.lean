import Covering.ProfileTable
import Mathlib.Tactic.DeriveFintype

/-! Rank-three realization. A column of size 2^e gives the letter
attached to it a discount (2-X)X^e in the power sum, with X=2^z. -/
open Finset
namespace Covers.Product.Column
noncomputable section

inductive Point (C T : Type) where
  | x | p | y (c : C) | u (t : T)
  deriving DecidableEq, Fintype

open Point
variable {I C : Type} [DecidableEq I] [DecidableEq C] (e : I → ℕ)
abbrev Clone := Σ i, Fin (2 ^ e i)
abbrev V (C : Type) := Point C (Clone e)

inductive Extra : Finset (V e C) → Prop where
  | pin (a b : C) (h : a ≠ b) : Extra {y a,y b,p}
  | link (a b : C) (h : a ≠ b) (t) : Extra {y a,y b,u t}
  | cross (a : C) (s t : Clone e) (h : s.1 ≠ t.1) : Extra {y a,u s,u t}

abbrev Aux (C : Type) [DecidableEq C] := {S : Finset (V e C) // Extra e S}
abbrev Edge (C : Type) [DecidableEq C] := (Clone e × Bool) ⊕ Aux e C

variable (L : I → C)
def graph : Edge e C → Finset (V e C)
  | .inl (t,false) => {x,p,u t}
  | .inl (t,true) => {y (L t.1),p,u t}
  | .inr S => S.val

def first (i : I) : Clone e := ⟨i,0⟩
def color (c : C) : V e C → V e C
  | x => y c
  | p => p
  | y a => y a
  | u t => u (first e t.1)

omit [DecidableEq I] [DecidableEq C] in
lemma first_inj : Function.Injective (first e) := fun _ _ h => congrArg Sigma.fst h

theorem rank (j : Edge e C) : (graph e L j).card = 3 := by
  rcases j with ⟨t,_|_⟩|⟨_,h⟩
  · simp [graph]
  · simp [graph]
  cases h with
  | pin a b h => simp [graph,h]
  | link a b h t => simp [graph,h]
  | cross a s t h =>
    have h' : s ≠ t := fun E => h (congrArg Sigma.fst E)
    simp [graph,h']

lemma main_aux (s : Clone e × Bool) (S : Aux e C) :
    graph e L (.inl s) ≠ graph e L (.inr S) := by
  rintro he
  have hp : p ∈ graph e L (.inr S) := he ▸ (by rcases s with ⟨s,_|_⟩ <;> simp [graph] :
    p ∈ graph e L (.inl s))
  have hu : u s.1 ∈ graph e L (.inr S) := he ▸ (by rcases s with ⟨s,_|_⟩ <;> simp [graph] :
    u s.1 ∈ graph e L (.inl s))
  rcases S with ⟨_,h⟩
  cases h <;> simp [graph] at hp hu

theorem simple : Function.Injective (graph e L) := by
  rintro (⟨s,i⟩|S) (⟨t,j⟩|T) h
  · have hu : u s ∈ graph e L (.inl (t,j)) := h ▸ (by cases i <;> simp [graph] :
      u s ∈ graph e L (.inl (s,i)))
    have h' : s = t := by cases j <;> simpa [graph] using hu
    subst t
    have hx := congrArg (fun A => x ∈ A) h
    cases i <;> cases j <;> simp [graph] at hx ⊢
  · exact (main_aux e L _ _ h).elim
  · exact (main_aux e L _ _ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

lemma proper_color (c : C) : proper (graph e L) (color e c) := by
  rintro (⟨t,_|_⟩|⟨_,h⟩)
  · simp [graph,color]
  · simp [graph,color]
  cases h with
  | pin a b h => simp [graph,h,color]
  | link a b h t => simp [graph,h,color]
  | cross a s t h =>
    have h' : s ≠ t := fun E => h (congrArg Sigma.fst E)
    simp [graph,h',color,(first_inj e).eq_iff,h]

variable [Nontrivial C]

instance : Nonempty (Edge e C) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne C
  exact ⟨.inr ⟨_,.pin a b h⟩⟩

theorem complete [Nonempty I] (g) (hg : proper (graph e L) g) :
    ∃ c : C, refines g (color e c) := by
  have he (i k : V e C) (j) (hi : i ∈ graph e L j) (hk : k ∈ graph e L j)
      (h : i ≠ k) : g i ≠ g k := fun hh => h (same_class _ hg _ _ hh j hi hk)
  obtain ⟨a,b,hab⟩ := exists_pair_ne C
  have hy : Function.Injective (fun c => g (y c)) := by
    intro c d H
    by_contra hh
    exact he _ _ (.inr ⟨_,.pin c d hh⟩) (by simp [graph] : y c ∈ _) (by simp [graph] : y d ∈ _)
      (by simp [hh]) H
  obtain ⟨c,hc⟩ : ∃ c, ∀ d, g x = g (y d) → c = d := by
    by_cases h : ∃ c, g x = g (y c)
    · obtain ⟨c,h⟩ := h
      exact ⟨c,fun d hd => hy (h.symm.trans hd)⟩
    exact ⟨a,fun d hd => (h ⟨d,hd⟩).elim⟩
  have hp (d : C) : g p ≠ g (y d) := by
    obtain ⟨w,h⟩ := exists_ne d
    exact he _ _ (.inr ⟨_,.pin w d h⟩) (by simp [graph]) (by simp [graph]) (by simp)
  have hu (t : Clone e) (d : C) : g (u t) ≠ g (y d) := by
    obtain ⟨w,h⟩ := exists_ne d
    exact he _ _ (.inr ⟨_,.link w d h t⟩) (by simp [graph]) (by simp [graph]) (by simp)
  have hux (t : Clone e) : g (u t) ≠ g x :=
    he _ _ (.inl (t,false)) (by simp [graph]) (by simp [graph]) (by simp)
  have hup (t : Clone e) : g (u t) ≠ g p :=
    he _ _ (.inl (t,false)) (by simp [graph]) (by simp [graph]) (by simp)
  have hi : Nonempty I := inferInstance
  · have hxp : g x ≠ g p :=
      he _ _ (.inl (first e hi.some,false)) (by simp [graph]) (by simp [graph]) (by simp)
    use c
    intro i j H
    cases i <;> cases j <;> simp only [color] <;> try rfl
    · exact (hxp H).elim
    · exact congrArg y (hc _ H)
    · exact (hux _ H.symm).elim
    · exact (hxp H.symm).elim
    · exact (hp _ H).elim
    · exact (hup _ H.symm).elim
    · exact congrArg y (hc _ H.symm).symm
    · exact (hp _ H.symm).elim
    · exact congrArg y (hy H)
    · exact (hu _ _ H.symm).elim
    · exact (hux _ H).elim
    · exact (hup _ H).elim
    · exact (hu _ _ H).elim
    rename_i s t
    have hst : s.1 = t.1 := by
      by_contra hn
      exact he (u s) (u t) (.inr ⟨_,.cross a s t hn⟩) (by simp [graph]) (by simp [graph])
        (by rintro H; cases H; exact hn rfl) H
    rw [hst]

end
end Covers.Product.Column
