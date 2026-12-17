import Msverify.K3.Independent.RankSmall

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ} {P S : Events n} {L R X E K H : Finset (Fin n)}
  {x y z k : Fin n} {e : Fin n → Fin n → Prop}

theorem Both.middle {x' y' : Fin n} (h : Both D b P x y z) (hd : b < D) (mid : D < E.card)
    (hi : E.card ≤ D+b) (hz : z ∉ E) (hx : x ∈ E)
    (mx : Exchange E x x') (my : Exchange E y y') : Both D b (E::P) x' y' z := by
  refine ⟨h.1.move ?_ mx (Or.inl rfl) my,h.2.move ?_ my (Or.inl rfl) mx⟩ <;>
    rw [Pass.iff,abs_le] <;> split_ifs <;> omega

theorem Packed.two (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (mid : D < E.card)
    (many : b < K.card) (dis : Disjoint E K) (sub : E ⊆ L) (ks : K ⊆ L)
    (all : ∀ k ∈ K, ∀ x ∈ E, ∀ z ∉ L, Both D b (E::P) k x z) :
    Packed D b (E::P) L := by
  have u := disjoint_left.mp dis
  have big : D+b < E.card + K.card := by omega
  have cross (i) (h : i ∈ E) (k) (r : k ∈ K) : Cross E K i k := Or.inl ⟨h,r⟩
  refine ⟨E ∪ K,Cross E K,union_subset sub ks,by rwa [card_union_of_disjoint dis],
    ?_,fun _ _ h => Or.symm h,?_,?_,?_,?_⟩
  · rintro x y (⟨i,j⟩|⟨j,i⟩)
    · exact ⟨mem_union_left _ i,mem_union_right _ j,fun h => u (h ▸ i) j⟩
    exact ⟨mem_union_right _ i,mem_union_left _ j,fun h => u (h.symm ▸ j) i⟩
  · intro x y z h hz
    rcases mem_union.mp hz with q|q <;> rcases h with ⟨i,j⟩|⟨i,j⟩
    · exact Or.inr (Or.inr ⟨q,j⟩)
    · exact Or.inl (Or.inr ⟨q,j⟩)
    · exact Or.inl (Or.inl ⟨i,q⟩)
    exact Or.inr (Or.inl ⟨i,q⟩)
  · intro x hx
    rcases mem_union.mp hx with q|q
    · exact ⟨K,many,cross _ q⟩
    exact ⟨E,hd.trans mid,fun i h => Or.inr ⟨h,q⟩⟩
  · rintro x y (⟨i,j⟩|⟨j,i⟩) z hz
    · exact (all _ j _ i _ hz).symm
    exact all _ i _ j _ hz
  intro X sx st cnt no
  rcases split_stable sx st cross with p|p
  · exact event_connected P hn hb hd dis many big cross p cnt
  exact (no ⟨E,mid.le,fun x hx i h => Or.inr ⟨h,p hx⟩⟩).elim

def Fan (E L : Finset (Fin n)) (x y : Fin n) :=
  x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ (x ∈ E ∨ y ∈ E)

theorem Pack.fan (g : Pack D b P L R e) (sub : E ⊆ L) (hb : 1 < b) (hd : b < D)
    (mid : D < E.card) (hi : E.card ≤ D+b) (inn : ¬ Stable e E) :
    Packed D b (E::P) L := by
  have one (x) (hx : x ∈ E) (y) (hy : y ∈ E ∪ R) (z) (hz : z ∉ L) :
      Both D b (E::P) x y z := by
    have out := mt (@sub z) hz
    rcases mem_union.mp hy with q|q
    · unfold Stable at inn
      push Not at inn
      obtain ⟨i,j,u,v,a⟩ := inn
      exact (g.edge a _ hz).middle hd mid hi out u (Or.inr ⟨u,hx⟩) (Or.inr ⟨v,q⟩)
    obtain ⟨i,u,a⟩ := g.cross inn _ q
    exact (g.edge a _ hz).middle hd mid hi out u (Or.inr ⟨u,hx⟩) (Or.inl rfl)
  have cross (x) (hx : x ∈ E ∪ R) (y) (hy : y ∈ E) (ne : x ≠ y) :
      Fan E (E ∪ R) x y := ⟨hx,mem_union_left _ hy,ne,Or.inr hy⟩
  refine ⟨E ∪ R,Fan E (E ∪ R),union_subset sub g.sub,
    g.size.trans_le (card_le_card subset_union_right),fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun _ _ h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩,?_,?_,?_,?_⟩
  · rintro x y z ⟨i,j,ne,h⟩ hz
    by_cases a : x = z
    · subst z; exact Or.inr ⟨j,i,ne.symm,h.symm⟩
    by_cases c : y = z
    · subst z; exact Or.inl ⟨i,j,ne,h⟩
    exact h.elim (fun u => Or.inl ⟨i,hz,a,Or.inl u⟩) (fun u => Or.inr ⟨j,hz,c,Or.inl u⟩)
  · intro x hx
    refine ⟨E.erase x,?_,fun y hy => cross _ hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm⟩
    by_cases h : x ∈ E
    · rw [card_erase_of_mem h]; omega
    rw [erase_eq_of_notMem h]; omega
  · rintro x y ⟨i,j,_,h|h⟩ z hz
    · exact one x h y j z hz
    exact (one y h x i z hz).symm
  intro X sx st cnt no
  have outside (x) (hx : x ∈ X) : x ∉ E := by
    intro u
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (hb.trans cnt)
    exact ne (by
      have a : i = x := by by_contra t; exact st hi hx (cross _ (sx hi) x u t)
      have c : j = x := by by_contra t; exact st hj hx (cross _ (sx hj) x u t)
      exact a.trans c.symm)
  exact (no ⟨E,mid.le,fun x hx y hy => cross _ (sx hx) _ hy (fun h => outside _ hx (h.symm ▸ hy))⟩).elim

theorem Pack.middle (g : Pack D b P L R e) (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (size : L.card ≤ 2*D) (sub : E ⊆ L) (mid : D < E.card) (hi : E.card ≤ D+b) :
    Packed D b (E::P) L := by
  by_cases st : Stable e E
  · have meet : ∃ x ∈ R, x ∈ E := by
      by_contra! dis
      have h : Disjoint R E := disjoint_left.mpr (fun a u => dis a u)
      have q := card_le_card (union_subset g.sub sub)
      rw [card_union_of_disjoint h] at q
      have := g.size
      omega
    obtain ⟨x,hx,u⟩ := meet
    obtain ⟨K,many,h⟩ := g.deg _ hx
    refine Packed.two hn hb hd mid many
      (disjoint_left.mpr (fun i a c => st u a (h i c))) sub
      (fun i c => g.sub (g.ends (h i c)).2.1) ?_
    intro k hk i w z hz
    exact ((g.edge (h k hk) z hz).middle hd mid hi (mt (@sub z) hz) u
      (Or.inr ⟨u,w⟩) (Or.inl rfl)).symm
  exact g.fan sub hb hd mid hi st

end Msverify.K3.LastEvent
