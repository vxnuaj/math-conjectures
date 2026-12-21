import Pivot

/-! Literal grid statements underlying the finite checks in Lemma 11.1. -/
open Finset
open scoped Classical
namespace Ferrers.Stab.Pivot
variable {X Y Z : Type} {P : Arr X Y Z} {p q r : Cell X Y Z}

def Apart (p q : Cell X Y Z) := p.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2

theorem Opp.apart (h : Opp P p q) : Apart p q := by
  rcases h with ⟨a,_,c,d,_,f,_⟩
  exact ⟨fun e => f (e ▸ a),fun e => d (e ▸ a),fun e => c (e ▸ a)⟩

theorem Nine.first (h : Nine P p q r) : Apart p q := by
  rcases h with ⟨a,b,_,d,e,_,_,_,_,_,_,_,_,n,_⟩
  exact ⟨fun x => e (x.symm ▸ n),fun y => d (y ▸ a),fun z => b (z ▸ a)⟩

theorem Nine.distinct (h : Nine P p q r) : Apart p q ∧ Apart q r ∧ Apart r p :=
  ⟨h.first,(cycle_next h).first,(cycle_next (cycle_next h)).first⟩

theorem Nine.opponents (h : Nine P p q r) (u : Cell X Y Z)
    (hu : u.1 ∈ ({p.1,q.1,r.1} : Set X) ∧ u.2.1 ∈ ({p.2.1,q.2.1,r.2.1} : Set Y) ∧
      u.2.2 ∈ ({p.2.2,q.2.2,r.2.2} : Set Z)) :
    Opp P p u ↔ u = (r.1,q.2) ∨ u = (r.1,r.2.1,q.2.2) := by
  constructor
  · intro g
    obtain ⟨x,y,z⟩ := g.apart
    obtain ⟨_,_,a,_,_,b,_⟩ := g
    rcases h with ⟨_,_,h2,_,_,_,_,_,_,h1,_⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    have i : u.1 = r.1 := (hu.1.resolve_left x.symm).resolve_left (fun e => b (e.symm ▸ h1))
    have k : u.2.2 = q.2.2 := (hu.2.2.resolve_left z.symm).resolve_right (fun e => a (e.symm ▸ h2))
    rcases hu.2.1.resolve_left y.symm with j|j
    · exact Or.inl (Prod.ext i (Prod.ext j k))
    exact Or.inr (Prod.ext i (Prod.ext j k))
  rintro (rfl|rfl)
  · exact role0 (P := P) ⟨(q.1,r.2),h⟩
  · exact role1 (P := P) ⟨(q.1,q.2.1,r.2.2),h⟩

theorem completion_product (hg : Good P) (p : Cell X Y Z) (v : Y × Z) (u : X × Y) :
    let C := {t | Mixing.completion P p v u t}
    C = (Prod.fst '' C) ×ˢ (Prod.snd '' C) := by
  intro C
  ext ⟨a,c⟩
  constructor
  · intro h
    exact ⟨⟨(a,c),h,rfl⟩,⟨(a,c),h,rfl⟩⟩
  rintro ⟨⟨⟨b,d⟩,h,rfl⟩,⟨⟨a',c'⟩,k,rfl⟩⟩
  exact switch_nine (q := (a',v)) (r := (u.1,u.2,d)) hg h k

end Ferrers.Stab.Pivot
