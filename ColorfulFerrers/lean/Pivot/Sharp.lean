import Pivot.Base
import Pivot.BoxThree

/-! The uniform paired layers already belong to the one-sided class. -/
open Finset Function
open scoped Classical
noncomputable section

namespace Ferrers.Stab.Pivot

variable {J : Type} {n : ℕ}

/-- Leaving a paired layer along an edge weakly increases the block rank.
In a tie the occupied endpoint must be a site, with one common bit. -/
theorem layer_edge {I : Type} (k : J → I → Fin n) {p q : Point (Layer.V I n)}
    (i : I) (hp : Layer.family k p) (nq : ¬ Layer.family k q)
    (le : ∀ j, j ≠ i → (q j).1 ≤ (p j).1) :
    (p i).1 ≤ (q i).1 ∧ ((p i).1 = (q i).1 → ∀ j, (p i).2 = (p j).2) := by
  rcases lt_or_ge (p i).1 (q i).1 with h|h
  · exact ⟨h.le,fun e => (h.ne e).elim⟩
  have weak (j) : (q j).1 ≤ (p j).1 := by
    by_cases e : j = i
    · exact e.symm ▸ h
    exact le j e
  rcases hp with lo | ⟨a,rfl⟩
  · exact (nq (.inl (Layer.close k weak lo))).elim
  exact ⟨le_of_not_gt fun lt => nq (.inl ⟨a.2,weak,i,lt⟩),fun _ _ => rfl⟩

variable (k : J → Fin 3 → Fin n)

/-- Opposite changes in membership on two parallel lines force equal
first-coordinate ranks and constant bits at both occupied endpoints. -/
theorem layer_crossX {x a y b z c : Fin n × Fin 2}
    (p : array (Layer.family k) (x,y,z)) (q : array (Layer.family k) (a,b,c))
    (r : ¬array (Layer.family k) (a,y,z)) (s : ¬array (Layer.family k) (x,b,c)) :
    x.1 = a.1 ∧ x.2 = y.2 ∧ x.2 = z.2 ∧ a.2 = b.2 ∧ a.2 = c.2 := by
  unfold array at p q r s
  have m := layer_edge k 0 p r (by
    intro j ne
    fin_cases j <;> first | exact (ne rfl).elim | exact le_rfl)
  have l := layer_edge k 0 q s (by
    intro j ne
    fin_cases j <;> first | exact (ne rfl).elim | exact le_rfl)
  have e : x.1 = a.1 := le_antisymm m.1 l.1
  exact ⟨e,m.2 e 1,m.2 e 2,l.2 e.symm 1,l.2 e.symm 2⟩

theorem layer_crossY {x a y b z c : Fin n × Fin 2}
    (p : array (Layer.family k) (x,y,z)) (q : array (Layer.family k) (a,b,c))
    (r : ¬array (Layer.family k) (x,b,z)) (s : ¬array (Layer.family k) (a,y,c)) :
    y.1 = b.1 ∧ y.2 = x.2 ∧ y.2 = z.2 ∧ b.2 = a.2 ∧ b.2 = c.2 := by
  unfold array at p q r s
  have m := layer_edge k 1 p r (by
    intro j ne
    fin_cases j <;> first | exact (ne rfl).elim | exact le_rfl)
  have l := layer_edge k 1 q s (by
    intro j ne
    fin_cases j <;> first | exact (ne rfl).elim | exact le_rfl)
  have e : y.1 = b.1 := le_antisymm m.1 l.1
  exact ⟨e,m.2 e 0,m.2 e 2,l.2 e.symm 0,l.2 e.symm 2⟩

/-- A checkerboard would equate two opposite labels via their shared
coordinate. In a dual failure two crossed directions force the same
equality. Neither argument needs incomparability of the blocks. -/
theorem layer_good_all : Good (array (Layer.family k)) := by
  constructor
  · intro x y b z c p q s r
    obtain ⟨e,h,_,g,_⟩ := layer_crossY k p q r s
    have eq : y = b := Prod.ext e (h.trans g.symm)
    exact r (eq ▸ p)
  · intro y x a z c p q s r
    obtain ⟨e,h,_,g,_⟩ := layer_crossX k p q r s
    have eq : x = a := Prod.ext e (h.trans g.symm)
    exact r (eq ▸ p)
  · intro z x a y b p q s r
    obtain ⟨e,_,h,_,g⟩ := layer_crossX k p q r s
    have eq : x = a := Prod.ext e (h.trans g.symm)
    exact r (eq ▸ p)
  · intro x a y b z c n m _ xbz xbc ayz ayc _
    obtain ⟨e,_,_,_,az⟩ := layer_crossX k xbc ayz m n
    obtain ⟨_,bx,bz,_,_⟩ := layer_crossY k xbz ayc n m
    have eq : x = a := Prod.ext e ((bx.symm.trans bz).trans az.symm)
    exact m (eq ▸ xbc)

theorem layer_good (_h : Layer.Anti k) : Good (array (Layer.family k)) :=
  layer_good_all k

/-- Uniform examples in the one-sided class exclude every positive
exponent below four, even when the target is any ample family. -/
theorem optimal_four (a c : ℝ) (ha : 0 < a) (ha' : a < 4) (hc : 0 < c) :
    ∃ t : ℕ, ∃ _ht : NeZero t,
      let k := Layer.stairs 2 t
      let o : Point (Layer.V (Fin 3) (Layer.size 2 t)) := fun _ => (0,0)
      Good (array (Layer.family k)) ∧
      0 < Hbox (Layer.law _ _) o univ (Layer.family k) ∧
      0 < Layer.quotient k o ∧ Layer.quotient k o < 1 ∧
      ∀ T, Ample univ T →
        Real.exp (-c * edits (Layer.law _ _) (Layer.family k) T ^ a) < Layer.quotient k o := by
  obtain ⟨t,ht,h⟩ := Layer.optimal_power 2 a c ha (by norm_num; exact ha') hc
  exact ⟨t,ht,layer_good _ (Layer.ascending 2 t),h⟩

end Ferrers.Stab.Pivot
