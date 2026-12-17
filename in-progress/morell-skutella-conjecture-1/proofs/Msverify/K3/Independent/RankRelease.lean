import Msverify.K3.Independent.RankMiddle

namespace Msverify.K3.LastEvent
open Finset Game Ratio Forward
variable {n D b : ℕ} {P S : Events n} {L R X E K H : Finset (Fin n)}
  {x y z k : Fin n} {e : Fin n → Fin n → Prop}

theorem Packed.inside (p : Packed D b P L) (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (size : L.card ≤ 2*D) (sub : E ⊆ L) (hi : E.card ≤ D+b) : Packed D b (E::P) L := by
  obtain ⟨R,e,g⟩ := p
  by_cases sm : E.card ≤ D
  · by_cases one : Stable e E
    · exact ⟨_,_,g.single hd.le sub sm one⟩
    exact g.reset hn hb hd sub sm one
  exact g.middle hn hb hd size sub (not_le.mp sm) hi

/-- Enough partners, including one supporting a pair in E. -/
def Exit (D b : ℕ) (P : Events n) (E L : Finset (Fin n)) : Prop :=
  ∃ K : Finset (Fin n), K ⊆ L \ E ∧ b < K.card ∧
    (∀ k ∈ K, ∀ i ∈ E, ∀ j ∉ L, Both D b (E::P) k i j) ∧
    ∃ k ∈ K, ∀ i ∈ E, ∀ j ∈ E, Available D b (E::P) i k j

theorem Pack.release (g : Pack D b P L R e) (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (sub : E ⊆ L) (sm : E.card ≤ D) (rest : (L \ E).card ≤ D) : Exit D b P E L := by
  classical
  let Y := R \ E
  let X := R ∩ E
  have sy : Y ⊆ L \ E := sdiff_subset_sdiff g.sub (Subset.refl _)
  have yD := (card_le_card sy).trans rest
  have sx : X ⊆ R := inter_subset_left
  have xe : X ⊆ E := inter_subset_right
  have sum : D+b < Y.card + X.card := by
    simpa [X,Y,card_sdiff_add_card_inter] using g.size
  have xD := (card_le_card xe).trans sm
  have cnt : b < X.card := by omega
  have eb := cnt.trans_le (card_le_card xe)
  let N := Y.filter fun k => ∃ x ∈ X, e x k
  have ny : N ⊆ Y := filter_subset ..
  have out (x k) (hx : x ∈ X) (a : e x k) (st : Stable e X) : k ∈ N := by
    have u := (g.ends a).2.1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,fun v => st hx (mem_inter.mpr ⟨u,v⟩) a⟩,x,hx,a⟩
  have full (st : ¬ Stable e X) : N = Y := by
    refine Subset.antisymm ny fun k hk => mem_filter.mpr ⟨hk,?_⟩
    exact g.cross st k (mem_sdiff.mp hk).1
  have many : b < N.card := by
    by_cases st : Stable e X
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
      obtain ⟨K,hK,h⟩ := g.deg _ (sx hx)
      exact hK.trans_le (card_le_card (show K ⊆ N from fun _ hk => out _ _ hx (h _ hk) st))
    rw [full st]; omega
  refine ⟨N,ny.trans sy,many,?_,?_⟩
  · intro k hk i hi j hj
    obtain ⟨u,x,hx,a⟩ := mem_filter.mp hk
    exact (g.edge (g.sym a) _ hj).small sm hd.le (fun q => (hj (sub q)).elim)
      (fun h => ((mem_sdiff.mp u).2 h).elim) (Or.inl rfl) (Or.inr ⟨xe hx,hi⟩) (Or.inl rfl)
  by_cases ok : D+b ≤ E.card + N.card
  · exact together P (by omega) hd.le hn
      (disjoint_left.mpr (fun _ h k => (mem_sdiff.mp (ny k)).2 h)) eb.le (by omega) ok
  have st : Stable e X := by by_contra bad; rw [full bad] at ok; have := card_le_card xe; omega
  have thin : ¬∃ K : Finset (Fin n), D ≤ K.card ∧ ∀ x ∈ X, ∀ k ∈ K, e x k := by
    rintro ⟨K,hK,h⟩
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    have := card_le_card (show K ⊆ N from fun _ hk => out _ _ hx (h _ hx _ hk) st)
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (hb.trans cnt)
  obtain ⟨x,hx,y,hy,_,_,k,a,w⟩ := g.more sx st cnt thin (· = i) ⟨i,hi,rfl⟩ ⟨j,hj,ne.symm⟩
  have hk := out x k hx a st
  refine ⟨k,hk,fun p hp q hq => w.1.move ?_ (Or.inr ⟨xe hx,hp⟩) (Or.inl rfl) (Or.inr ⟨xe hy,hq⟩)⟩
  rw [Pass.iff,if_pos (xe hx),if_neg (mem_sdiff.mp (ny hk)).2,if_pos (xe hy),abs_le]
  omega

end Msverify.K3.LastEvent
