/- The ordinary middle event pulls a suffix back to a two-line geometry. -/
import Msverify.K3.Independent.RankGeoTerminalPair
import Msverify.K3.Independent.RankGeoMoves

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B W : Finset (Fin n)} {x y z : Fin n} {r : Rank n} {F : Frame n}

namespace Middle

/-- Use the old line containing E if there is one, and E otherwise. -/
structure Cover (r : Rank n) (E W : Finset (Fin n)) : Prop where
  sub : E ⊆ W
  kind : W = E ∨ ∃ x y, r.Q x y ∧ W = r.ln x y
  unique : ∀ {x y}, r.Q x y → E ⊆ r.ln x y → W = r.ln x y

theorem cover (g : r.Good D) (lo : D < E.card) : ∃ W, Cover r E W := by
  obtain ⟨x,hx,y,hy,q⟩ := g.two lo
  by_cases h : E ⊆ r.ln x y
  · exact ⟨_,h,.inr ⟨x,y,q,rfl⟩,fun p sub => g.ln_eq p (sub hx) (sub hy) q⟩
  refine ⟨E,Subset.rfl,.inl rfl,?_⟩
  intro a c p sub
  exact (h (by rw [g.ln_eq p (sub hx) (sub hy) q]; exact sub)).elim

variable (g : r.Good D) (c : Cover r E W)

include g c in
theorem cross (hx : x ∈ W) (he : x ∉ E) (hy : y ∉ W) : r.Q x y := by
  rcases c.kind with e|⟨i,j,_,e⟩
  · exact (he (e ▸ hx)).elim
  rw [e,Rank.mem_ln] at hx hy
  by_contra a
  exact hx (g.rot (g.replace (g.alt (not_not.mp hy)) (g.pq a)))

def model : TwoLines n where
  A := E
  W := W
  sub := c.sub
  Q x y := x ≠ y ∧ (x ∈ E ∨ y ∈ E ∨ ((x ∉ W ∨ y ∉ W) ∧ r.Q x y))
  irrefl := by grind
  sym := by
    rintro x y ⟨xy,h⟩
    refine ⟨xy.symm,?_⟩
    rcases h with h|h|⟨h,q⟩
    · exact .inr (.inl h)
    · exact .inl h
    exact .inr (.inr ⟨h.symm,g.sym q⟩)
  sep := by
    rintro x y z ⟨xy,h⟩
    by_cases xz : x = z
    · subst z
      exact .inr ⟨xy,h⟩
    by_cases zy : z = y
    · subst z
      exact .inl ⟨xy,h⟩
    rcases h with h|h|⟨h,q⟩
    · exact .inl ⟨xz,.inl h⟩
    · exact .inr ⟨zy,.inr (.inl h)⟩
    by_cases ze : z ∈ E
    · exact .inl ⟨xz,.inr (.inl ze)⟩
    by_cases zw : z ∈ W
    · rcases h with hx|hy
      · exact .inl ⟨xz,.inr (.inr ⟨.inl hx,g.sym (cross g c zw ze hx)⟩)⟩
      exact .inr ⟨zy,.inr (.inr ⟨.inr hy,cross g c zw ze hy⟩)⟩
    rcases g.sep (z:=z) q with a|a
    · exact .inl ⟨xz,.inr (.inr ⟨.inr zw,a⟩)⟩
    exact .inr ⟨zy,.inr (.inr ⟨.inl zw,a⟩)⟩
  apartA := by grind
  apartW := by
    intro x y hx hy
    refine ⟨by grind,?_⟩
    by_cases he : x ∈ E
    · exact .inl he
    exact .inr (.inr ⟨.inr hy,cross g c hx he hy⟩)
  center := by grind

theorem pt_in (hx : x ∈ E) : (model g c).rank.pt x = {x} := by
  ext y
  simp [model,TwoLines.rank,hx,eq_comm]

theorem pt_mid (hx : x ∈ W) (he : x ∉ E) : (model g c).rank.pt x = W \ E := by
  ext y
  rw [Rank.mem_pt,mem_sdiff]
  simp only [model,TwoLines.rank]
  have := cross g c (y:=y) hx he
  grind

theorem pt_out (hx : x ∉ W) : (model g c).rank.pt x = r.pt x \ E := by
  ext y
  rw [Rank.mem_pt,mem_sdiff,Rank.mem_pt]
  simp only [model,TwoLines.rank]
  have he : x ∉ E := fun h => hx (c.sub h)
  have := g.irrefl x
  grind

theorem bounds (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    (lo : D < E.card) (hi : E.card ≤ D+b) : (model g c).Bounds D b := by
  have cap : W.card ≤ 2*D := by
    rcases c.kind with e|⟨x,y,q,e⟩
    · rw [e]; omega
    rw [e]
    exact g.lcap q
  have pc (x : Fin n) : ((model g c).rank.pt x).card ≤ D := by
    by_cases he : x ∈ E
    · rw [pt_in g c he,card_singleton]; omega
    by_cases hx : x ∈ W
    · rw [pt_mid g c hx he,card_sdiff_of_subset c.sub]; omega
    rw [pt_out g c hx]
    exact (card_le_card sdiff_subset).trans (g.pcap _)
  refine ⟨pc,cap,?_,?_⟩
  · change Eᶜ.card ≤ D+b
    have := card_add_card_compl E
    rw [Fintype.card_fin] at this
    omega
  intro x hx y hy
  rw [pt_in g c hx,card_singleton]
  have := pc y
  omega

include g c in
theorem extend (hz : z ∉ W) (h : r.Q z y) : ∃ i ∈ E, r.U z y i := by
  by_contra! fail
  exact hz ((c.unique h (fun i hi => Rank.mem_ln.mpr (fail i hi))).symm ▸ g.self_ln z y)

theorem ordered (lo : D < E.card) (hx : x ∈ E) (hz : z ∉ W)
    (u : (model g c).rank.U x y z) : r.Move D E x y z := by
  have ze : z ∉ E := fun h => hz (c.sub h)
  refine ⟨by rw [Rank.Count,if_neg lo.not_ge]; exact ⟨.inl hx,fun h => ze h.2.2⟩,?_⟩
  by_cases hy : y ∈ E
  · obtain ⟨i,hi,q⟩ := g.exists_Q lo z
    obtain ⟨j,hj,v⟩ := extend g c hz q
    exact ⟨i,j,z,.inr ⟨hx,hi⟩,.inr ⟨hy,hj⟩,.inl rfl,g.rot v⟩
  have q : r.Q y z := ((u.2.2.1.2.resolve_left hy).resolve_left ze).2
  obtain ⟨i,hi,v⟩ := extend g c hz (g.sym q)
  exact ⟨i,y,z,.inr ⟨hx,hi⟩,.inl rfl,.inl rfl,g.rev v⟩

theorem advances (lo : D < E.card) : (model g c).rank.Advances r D E := by
  have swap {a i j : Fin n} (m : r.Move D E a i j) : r.Move D E i a j := by
    obtain ⟨ct,x,y,z,h,k,l,v⟩ := m
    exact ⟨ct.swap,y,x,z,k,h,l,g.swap v⟩
  have flip {a i j : Fin n} (m : r.Move D E a i j) : r.Move D E a j i := by
    obtain ⟨ct,x,y,z,h,k,l,v⟩ := m
    exact ⟨ct.flip,x,z,y,h,l,k,g.flip v⟩
  have first {x y z : Fin n} (hx : x ∈ E) (u : (model g c).rank.U x y z) :
      r.Move D E x y z := by
    rcases u.2.2.2.2 with h|h|h
    · exact (h (c.sub hx)).elim
    · exact flip (ordered g c lo hx h ((model g c).flip u))
    exact ordered g c lo hx h u
  intro x y z u
  rcases u.2.2.2.1 with h|h|h
  · exact first h u
  · exact swap (first h ((model g c).swap u))
  exact flip (swap (first h ((model g c).swap ((model g c).flip u))))

include c in
theorem inherited (hi : E.card ≤ D+b) (large : D+b < W.card) : r.Line D b W := by
  refine ⟨large,c.kind.resolve_left ?_⟩
  intro eq
  rw [eq] at large
  omega

theorem point (hb : 1 < b) (lo : D < E.card) (hi : E.card ≤ D+b)
    (old : r.At F D b S) (new : (model g c).rank.At F D b (S ++ [E]))
    (h : (model g c).rank.Point b B) : PointCase D b T F B (S ++ [E]) := by
  have m : (model g c).rank.Advances r D E := advances g c lo
  obtain ⟨large,x,rfl⟩ := h
  by_cases he : x ∈ E
  · rw [pt_in g c he,card_singleton] at large
    omega
  by_cases hx : x ∈ W
  · rw [pt_mid g c hx he] at large ⊢
    have we : W \ E ∪ E = W := sdiff_union_of_subset c.sub
    apply m.pivot g old new disjoint_sdiff_self_right lo
    · rw [we]
      rw [card_sdiff_of_subset c.sub] at large
      exact inherited c hi (by omega)
    rw [we]
    intro k hk i hi v hv
    obtain ⟨kw,ke⟩ := mem_sdiff.mp hk
    let p := model g c
    exact ⟨p.sym (p.apartA hi ke),p.apartW kw hv,p.apartW (c.sub hi) hv,
      .inr (.inl hi),.inr (.inr hv)⟩
  rw [pt_out g c hx] at large ⊢
  have le := card_le_card (sdiff_subset (s:=r.pt x) (t:=E))
  apply m.outside g old new disjoint_sdiff_self_right
    (show r.Point b (r.pt x) from ⟨large.trans_le le,x,rfl⟩) sdiff_subset
  · intro i hi
    by_cases ie : i ∈ E
    · exact mem_union_right _ ie
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,ie⟩)
  intro sub
  exact lo.not_ge ((card_le_card sub).trans (g.pcap x))

theorem next (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) (lo : D < E.card)
    (hi : E.card ≤ D+b) : Next D b E r (model g c).rank := by
  have h := bounds g c hn hb hd lo hi
  have m : (model g c).rank.Advances r D E := advances g c lo
  refine ⟨h.good hd,m,fun old new _ h => point g c hb lo hi old new h,?_⟩
  intro T F S old new L line
  have eq : L = W := h.large line
  subst L
  exact m.lineInside old new hd hi c.sub (inherited c hi line.1)

end Middle

theorem middle {D b n : ℕ} (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D)
    {r : Rank n} (g : r.Good D) {E : Finset (Fin n)} (lo : D < E.card)
    (hi : E.card ≤ D+b) : ∃ r', Next D b E r r' := by
  obtain ⟨W,c⟩ := Middle.cover g lo
  exact ⟨_,Middle.next g c hn hb hd lo hi⟩

end Msverify.K3.LastEvent.Geo
