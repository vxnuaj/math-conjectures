/- Carry a failed ordinary label, attainable companion pairs, and a
directed obstruction through the events with a surviving large point. -/
import Msverify.K3.Independent.RankArrows
import Msverify.K3.Independent.RankArrowsPairs
import Msverify.K3.Independent.RankCore

namespace Msverify.K3.LastEvent.PointTrace

open Finset Forward RankArrows

variable {n D b : ℕ} {P S : Events n} {T : Pos n → Prop}
  {A B B' K E : Finset (Fin n)} {x y z i j k : Fin n}

theorem stay (x : Fin n) : Exchange E x x := Or.inl rfl
theorem rev (h : Exchange E x y) : Exchange E y x :=
  h.elim (fun t => Or.inl t.symm) (fun t => Or.inr t.symm)
theorem comp (f : Exchange E x y) (g : Exchange E y z) : Exchange E x z := by
  rcases f with rfl|f
  · exact g
  rcases g with rfl|g
  · exact Or.inr f
  exact Or.inr ⟨f.1,g.2⟩
theorem same (f : Exchange E x y) : x ∈ E ↔ y ∈ E := by
  rcases f with rfl|f
  · rfl
  exact iff_of_true f.1 f.2

theorem change (h : Hit D b T (S ++ [E]) x y z) {u v w : Fin n}
    (fit : Pass D b E u v w) (p : Exchange E u x) (q : Exchange E v y)
    (r : Exchange E w z) : Hit D b T (S ++ [E]) u v w := by
  rcases h with h|h
  · obtain ⟨_,a,c,d,m,t,l,h'⟩ := ends_step.mp h
    exact Or.inl (ends_step.mpr ⟨fit,a,c,d,comp p m,comp q t,comp r l,h'⟩)
  obtain ⟨_,a,c,d,m,t,l,h'⟩ := ends_step.mp h
  exact Or.inr (ends_step.mpr ⟨fit.symm,a,c,d,comp q m,comp p t,comp r l,h'⟩)

theorem point_pass (hd : b < D) (small : E.card ≤ D) (nx : x ∉ E) (ny : y ∉ E)
    (k : Fin n) : Pass D b E k y x ∧ Pass D b E x y k := by
  rw [Pass.iff,Pass.iff,if_neg nx,if_neg ny,if_neg nx,abs_le,abs_le]
  split_ifs <;> omega

theorem arrow_pass (hd : b < D) (size : E.card ≤ D+b)
    (nk : k ∉ E) (one : D < E.card → x ∈ E ∨ y ∈ E)
    (two : x ∈ E → y ∈ E → b ≤ E.card) : Pass D b E k y x := by
  rw [Pass.iff,if_neg nk,abs_le]
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · have := two hx hy
      rw [if_pos hx,if_pos hy]; omega
    rw [if_pos hx,if_neg hy]; omega
  by_cases hy : y ∈ E
  · rw [if_neg hx,if_pos hy]; omega
  have le : E.card ≤ D := le_of_not_gt fun a => (one a).elim hx hy
  rw [if_neg hx,if_neg hy]; omega

theorem pair_pass (hd : b < D) (size : E.card ≤ D+b)
    (nk : k ∉ E) (one : D < E.card → x ∈ E ∨ y ∈ E)
    (two : x ∈ E → y ∈ E → D < E.card) :
    Pass D b E k y x ∧ Pass D b E x y k := by
  refine ⟨arrow_pass hd size nk one (fun a c => hd.le.trans (two a c).le),?_⟩
  rw [Pass.iff,if_neg nk,abs_le]
  by_cases hx : x ∈ E
  · by_cases hy : y ∈ E
    · have := two hx hy
      rw [if_pos hx,if_pos hy]; omega
    rw [if_pos hx,if_neg hy]; omega
  by_cases hy : y ∈ E
  · rw [if_neg hx,if_pos hy]; omega
  have le : E.card ≤ D := le_of_not_gt fun a => (one a).elim hx hy
  rw [if_neg hx,if_neg hy]; omega

/-- The first companion and the fixed point member can take the light
label in either order, with the second companion heavy. -/
def Ready (D b : ℕ) (P : Events n) (K : Finset (Fin n)) (x y : Fin n) : Prop :=
  ∀ k ∈ K, Available D b P k y x ∧ Available D b P x y k

def Supply (D b : ℕ) (P : Events n) (K B : Finset (Fin n)) : Prop :=
  Cover D Bᶜ (fun x y => Ready D b P K x y ∨ Ready D b P K y x)

def Block (D b : ℕ) (T : Pos n → Prop) (S : Events n) (B : Finset (Fin n))
    (k : Fin n) : Prop :=
  ¬ Wins D b Bᶜ (fun x y => Hit D b T S k y x)

theorem Ready.inside (h : Ready D b P K x y) (hd : b < D)
    (small : E.card ≤ D) (nx : x ∉ E) (ny : y ∉ E) : Ready D b (E::P) K x y := by
  intro k hk
  obtain ⟨u,v⟩ := point_pass hd small nx ny k
  obtain ⟨a,c⟩ := h _ hk
  exact ⟨a.move u (stay _) (stay _) (stay _),c.move v (stay _) (stay _) (stay _)⟩

theorem Ready.outside (h : Ready D b P K x y) (hd : b < D)
    (size : E.card ≤ D+b) (dis : Disjoint E K)
    (one : D < E.card → x ∈ E ∨ y ∈ E)
    (two : x ∈ E → y ∈ E → D < E.card)
    (m : Exchange E x i) (t : Exchange E y j) : Ready D b (E::P) K i j := by
  intro k hk
  obtain ⟨u,v⟩ := pair_pass hd size (fun e => disjoint_left.mp dis e hk) one two
  obtain ⟨a,c⟩ := h _ hk
  exact ⟨a.move u (stay _) t m,c.move v m t (stay _)⟩

theorem Supply.inside (h : Supply D b P K B)
    (hd : b < D) (small : E.card ≤ D) (sub : E ⊆ B) : Supply D b (E::P) K B := by
  refine Cover.mono h ?_
  intro x hx y hy _ edge
  have nx : x ∉ E := fun he => mem_compl.mp hx (sub he)
  have ny : y ∉ E := fun he => mem_compl.mp hy (sub he)
  exact edge.imp (fun a => a.inside hd small nx ny) (fun a => a.inside hd small ny nx)

theorem room_of_point (hn : n = 2*D+b) (big : b < B.card) : Bᶜ.card < 2*D := by
  rw [card_compl,Fintype.card_fin]
  have hi := card_le_univ B
  rw [Fintype.card_fin] at hi
  omega

theorem Supply.outside (h : Supply D b P K B) (hd : b < D) (size : E.card ≤ D+b)
    (dis : Disjoint E B) (sub : K ⊆ B) (ext : B ⊆ B') (room : Bᶜ.card < 2*D) :
    Supply D b (E::P) K B' := by
  have eb : E ⊆ Bᶜ := fun _ he => mem_compl.mpr fun h => disjoint_left.mp dis he h
  have bo : B'ᶜ ⊆ Bᶜ := fun _ a => mem_compl.mpr fun c => mem_compl.mp a (ext c)
  have ek := Disjoint.mono_right sub dis
  refine Cover.push h eb bo room ?_
  intro u _ v _ _ one two x _ y _ _ edge m t
  rw [same m,same t] at one two
  exact edge.imp (fun a => a.outside hd size ek one two (rev m) (rev t))
    (fun a => a.outside hd size ek (fun big => (one big).symm)
      (fun p q => two q p) (rev t) (rev m))

theorem Block.inside (h : Block D b T (S ++ [E]) B k)
    (hd : b < D) (small : E.card ≤ D) (sub : E ⊆ B) : Block D b T S B k := by
  intro win
  refine h (win.mono ?_)
  intro x hx y hy _ hit
  have nx : x ∉ E := fun he => mem_compl.mp hx (sub he)
  have ny : y ∉ E := fun he => mem_compl.mp hy (sub he)
  exact hit.back (point_pass hd small nx ny k).1 (stay _) (stay _) (stay _)

theorem Block.outside (h : Block D b T (S ++ [E]) B k) (hd : b < D)
    (size : E.card ≤ D+b) (dis : Disjoint E B) (ext : B ⊆ B') (sub : B' ⊆ B ∪ E)
    (bk : k ∈ B) (room : Bᶜ.card < 2*D) : Block D b T S B' k := by
  intro win
  have eq : B'ᶜ ∪ E = Bᶜ := by rw [disjoint_left] at dis; ext; simp; grind
  apply h
  rw [← eq] at room ⊢
  refine win.pullback hd.le room ?_
  intro x _ y _ _ one two i _ j _ _ hit m t
  have nk : k ∉ E := fun he => disjoint_left.mp dis he bk
  exact hit.back (arrow_pass hd size nk one two) (stay _) t m

end Msverify.K3.LastEvent.PointTrace
