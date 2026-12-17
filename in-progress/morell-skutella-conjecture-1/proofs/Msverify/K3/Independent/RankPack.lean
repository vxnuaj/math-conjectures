import Msverify.K3.Independent.RankPrefix
import Msverify.K3.Independent.RankLine

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ} {P S : Events n} {L R X E K H : Finset (Fin n)}
  {x y z k : Fin n} {e : Fin n → Fin n → Prop}

/-- An edge supports both assignments of light, independently of an exterior heavy. -/
def Both (D b : ℕ) (P : Events n) (x y k : Fin n) : Prop :=
  Available D b P x k y ∧ Available D b P y k x

theorem Both.symm (h : Both D b P x y k) : Both D b P y x k := And.symm h

theorem Both.small {x' y' k' : Fin n} (h : Both D b P x y k) (sm : E.card ≤ D)
    (hb : b ≤ D) (one : k ∈ E → x ∉ E ∧ y ∉ E) (two : x ∈ E → y ∈ E → b ≤ E.card)
    (mx : Exchange E x x') (my : Exchange E y y') (mk : Exchange E k k') :
    Both D b (E::P) x' y' k' := by
  refine ⟨h.1.move ?_ mx mk my,h.2.move ?_ my mk mx⟩ <;>
    rw [Pass.iff,abs_le] <;> split_ifs <;> grind

def Stable (e : Fin n → Fin n → Prop) (X : Finset (Fin n)) : Prop :=
  ∀ ⦃x y⦄, x ∈ X → y ∈ X → ¬ e x y

def Connected (D b : ℕ) (P : Events n) (e : Fin n → Fin n → Prop)
    (X : Finset (Fin n)) : Prop :=
  ∀ W : Fin n → Prop, (∃ x ∈ X, W x) → (∃ y ∈ X, ¬W y) →
    ∃ x ∈ X, ∃ y ∈ X, W x ∧ ¬W y ∧ ∃ k, e x k ∧ Both D b P x y k

structure Pack (D b : ℕ) (P : Events n) (L R : Finset (Fin n))
    (e : Fin n → Fin n → Prop) : Prop where
  sub : R ⊆ L
  size : D+b < R.card
  ends : ∀ ⦃x y⦄, e x y → x ∈ R ∧ y ∈ R ∧ x ≠ y
  sym : ∀ ⦃x y⦄, e x y → e y x
  tri : ∀ ⦃x y z⦄, e x y → z ∈ R → e x z ∨ e y z
  deg : ∀ x ∈ R, ∃ K : Finset (Fin n), b < K.card ∧ ∀ y ∈ K, e x y
  edge : ∀ ⦃x y⦄, e x y → ∀ z ∉ L, Both D b P x y z
  more : ∀ ⦃X⦄, X ⊆ R → Stable e X → b < X.card →
    (¬ ∃ K : Finset (Fin n), D ≤ K.card ∧ ∀ x ∈ X, ∀ k ∈ K, e x k) → Connected D b P e X

def Packed (D b : ℕ) (P : Events n) (L : Finset (Fin n)) : Prop :=
  ∃ R e, Pack D b P L R e

theorem Pack.neighbor (g : Pack D b P L R e) (sub : X ⊆ R) (st : Stable e X)
    (hx : x ∈ X) (hy : y ∈ X) (h : e x k) : e y k :=
  g.sym ((g.tri h (sub hy)).resolve_left (st hx hy))

theorem Packed.start (P : Events n) (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (sub : H ⊆ L) (big : D+b < H.card) : Packed D b (H::P) L := by
  refine ⟨H,fun x y => x ∈ H ∧ y ∈ H ∧ x ≠ y,
    sub,big,fun _ _ h => h,fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩,?_,?_,?_,?_⟩
  · intro x y z a c
    by_cases h : x = z
    · exact Or.inr ⟨a.2.1,c,h ▸ a.2.2.symm⟩
    exact Or.inl ⟨a.1,c,h⟩
  · intro x hx
    refine ⟨H.erase x,by rw [card_erase_of_mem hx]; omega,fun y hy => ?_⟩
    exact ⟨hx,mem_of_mem_erase hy,(mem_erase.mp hy).1.symm⟩
  · intro x y a z hz
    exact ⟨exterior P (by omega) hd.le hn big a.1 a.2.1 (mt (@sub z) hz),
      exterior P (by omega) hd.le hn big a.2.1 a.1 (mt (@sub z) hz)⟩
  intro X hx st cnt
  obtain ⟨x,hx',y,hy',ne⟩ := one_lt_card.mp (hb.trans cnt)
  exact (st hx' hy' ⟨hx hx',hx hy',ne⟩).elim

theorem Pack.miss (g : Pack D b P L R e) {L' : Finset (Fin n)} (hb : b ≤ D)
    (ext : L ⊆ L') (sm : E.card ≤ D) (dis : Disjoint E L) :
    Pack D b (E::P) L' R e := by
  have out (x) (h : x ∈ R) : x ∉ E := fun hx => disjoint_left.mp dis hx (g.sub h)
  refine ⟨g.sub.trans ext,g.size,g.ends,g.sym,g.tri,g.deg,?_,?_⟩
  · intro x y a z hz
    have hx := out _ (g.ends a).1
    exact (g.edge a z (mt (@ext z) hz)).small sm hb
      (fun _ => ⟨hx,out _ (g.ends a).2.1⟩) (fun h => (hx h).elim)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  intro X sub st cnt no W yes neg
  obtain ⟨x,hx,y,hy,u,v,k,a,h⟩ := g.more sub st cnt no W yes neg
  exact ⟨x,hx,y,hy,u,v,k,a,h.small sm hb (fun _ => ⟨out x (sub hx),out y (sub hy)⟩)
    (fun h => (out x (sub hx) h).elim) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)⟩

end Msverify.K3.LastEvent
