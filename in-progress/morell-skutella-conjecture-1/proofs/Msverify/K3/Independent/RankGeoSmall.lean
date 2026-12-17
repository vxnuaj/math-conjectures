/- The backward update when a small event meets two or more old points. -/
import Msverify.K3.Independent.RankGeoThin

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B B' L L' : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}

namespace Rank

/-- Collapse the event to one point separate from all exterior points. -/
def collapse (r : Rank n) (D : ℕ) (E : Finset (Fin n)) : Rank n where
  Q x y := if x ∈ E then y ∉ E else y ∈ E ∨ r.Q x y
  U := r.Move D E

namespace Collapse

theorem irr (g : r.Good D) (x : Fin n) : ¬ (r.collapse D E).Q x x := by
  by_cases hx : x ∈ E <;> simp [collapse,hx,g.irrefl]

theorem sym (g : r.Good D) (q : (r.collapse D E).Q x y) : (r.collapse D E).Q y x := by
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp [collapse,hx,hy] at *
  exact g.sym q

theorem sep (g : r.Good D) (q : (r.collapse D E).Q x y) :
    (r.collapse D E).Q x z ∨ (r.collapse D E).Q z y := by
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> by_cases hz : z ∈ E <;>
    simp [collapse,hx,hy,hz] at *
  exact g.sep q

theorem swap (g : r.Good D) (u : (r.collapse D E).U x y z) :
    (r.collapse D E).U y x z := by
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := u
  exact ⟨ct.swap,j,i,k,c,a,d,g.swap v⟩

theorem flip (g : r.Good D) (u : (r.collapse D E).U x y z) :
    (r.collapse D E).U x z y := by
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := u
  exact ⟨ct.flip,i,k,j,a,d,c,g.flip v⟩

theorem indep (g : r.Good D) (sm : E.card ≤ D) (u : (r.collapse D E).U x y z) :
    (r.collapse D E).Q x y := by
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := u
  by_cases hx : x ∈ E
  · rw [Count,if_pos sm] at ct
    simpa [collapse,hx] using ct.1 hx
  by_cases hy : y ∈ E
  · simp [collapse,hx,hy]
  obtain rfl := exchange_fixed hx a
  obtain rfl := exchange_fixed hy c
  simpa [collapse,hx,hy] using g.indep v

theorem external (sm : E.card ≤ D) (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E) :
    (r.collapse D E).U x y z ↔ r.U x y z := by
  constructor
  · rintro ⟨_,i,j,k,a,c,d,v⟩
    obtain rfl := exchange_fixed hx a
    obtain rfl := exchange_fixed hy c
    obtain rfl := exchange_fixed hz d
    exact v
  intro u
  exact ⟨by simp [Count,sm,hx,hy],x,y,z,.inl rfl,.inl rfl,.inl rfl,u⟩

theorem mixed (sm : E.card ≤ D) (hx : x ∈ E) (hy : y ∉ E) (hz : z ∉ E) :
    (r.collapse D E).U x y z ↔ ∃ i ∈ E, r.U i y z := by
  constructor
  · rintro ⟨_,i,j,k,a,c,d,v⟩
    obtain rfl := exchange_fixed hy c
    obtain rfl := exchange_fixed hz d
    exact ⟨i,exchange_within hx a,v⟩
  rintro ⟨i,hi,v⟩
  exact ⟨by simp [Count,sm,hy,hz],i,y,z,.inr ⟨hx,hi⟩,.inl rfl,.inl rfl,v⟩

theorem aug (g : r.Good D) (sm : E.card ≤ D) (wide : ∀ x, ∃ i ∈ E, r.Q x i)
    (u : (r.collapse D E).U x y z) (q : (r.collapse D E).Q x w) :
    (r.collapse D E).U x y w ∨ (r.collapse D E).U x w z := by
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := u
  rw [Count,if_pos sm] at ct
  by_cases hx : x ∈ E
  · have hw : w ∉ E := by simpa [collapse,hx] using q
    have hy := ct.1 hx
    have hz := ct.2.1 hx
    obtain rfl := exchange_fixed hy c
    obtain rfl := exchange_fixed hz d
    rw [mixed sm hx hy hw,mixed sm hx hw hz]
    have hi := exchange_within hx a
    by_cases qi : r.Q i w
    · exact (g.aug v qi).imp (fun h => ⟨i,hi,h⟩) (fun h => ⟨i,hi,h⟩)
    -- The original witness is parallel to w. Replace it by w, then
    -- augment with a second event witness in a different point.
    obtain ⟨p,hp,pq⟩ := wide w
    rcases g.aug (g.replace v qi) pq with h|h
    · exact .inl ⟨p,hp,g.rev h⟩
    exact .inr ⟨p,hp,g.swap h⟩
  obtain rfl := exchange_fixed hx a
  by_cases hw : w ∈ E
  · by_cases hy : y ∈ E
    · exact .inr ⟨by simp [Count,sm,hx,ct.2.2 hy],x,j,k,.inl rfl,
        .inr ⟨hw,exchange_within hy c⟩,d,v⟩
    by_cases hz : z ∈ E
    · exact .inl ⟨by simp [Count,sm,hx,hy],x,j,k,.inl rfl,c,
        .inr ⟨hw,exchange_within hz d⟩,v⟩
    obtain rfl := exchange_fixed hy c
    obtain rfl := exchange_fixed hz d
    obtain ⟨p,hp,pq⟩ := wide x
    rcases g.aug v pq with h|h
    · exact .inl ⟨by simp [Count,sm,hx,hy],x,y,p,.inl rfl,.inl rfl,.inr ⟨hw,hp⟩,h⟩
    exact .inr ⟨by simp [Count,sm,hx,hz],x,p,z,.inl rfl,.inr ⟨hw,hp⟩,.inl rfl,h⟩
  have q' : r.Q x w := by simpa [collapse,hx,hw] using q
  rcases g.aug v q' with h|h
  · exact .inl ⟨by simp [Count,sm,hx,hw],x,j,w,.inl rfl,c,.inl rfl,h⟩
  exact .inr ⟨by simp [Count,sm,hx,hw],x,w,k,.inl rfl,.inl rfl,d,h⟩

theorem pt_in (r : Rank n) (D : ℕ) (hx : x ∈ E) : (r.collapse D E).pt x = E := by
  ext y
  simp [collapse,hx]

theorem pt_out (r : Rank n) (D : ℕ) (hx : x ∉ E) :
    (r.collapse D E).pt x = r.pt x \ E := by
  ext y
  simp [collapse,hx,and_comm]

theorem pcap (g : r.Good D) (sm : E.card ≤ D) (x : Fin n) :
    ((r.collapse D E).pt x).card ≤ D := by
  by_cases hx : x ∈ E
  · rwa [pt_in _ _ hx]
  rw [pt_out _ _ hx]
  exact (card_le_card sdiff_subset).trans (g.pcap _)

/-- The three possible line shapes yield all three nonterminal trace cases. -/
inductive Shape (r : Rank n) (E : Finset (Fin n)) : Finset (Fin n) → Prop where
  | inside {a c} (q : r.Q a c) (sub : E ⊆ r.ln a c) : Shape r E (r.ln a c)
  | outside {a c} (q : r.Q a c) : Shape r E (r.ln a c \ E)
  | split (c) : Shape r E (E ∪ r.pt c)

theorem ln_mixed (g : r.Good D) (sm : E.card ≤ D) (wide : ∀ x, ∃ i ∈ E, r.Q x i)
    (hx : x ∈ E) (hy : y ∉ E) : Shape r E ((r.collapse D E).ln x y) := by
  obtain ⟨p,hp,pq⟩ := wide y
  have inc (z : Fin n) (hz : z ∈ E) : z ∈ (r.collapse D E).ln x y := by
    apply mem_ln.mpr
    rintro ⟨ct,_⟩
    rw [Count,if_pos sm] at ct
    exact ct.2.1 hx hz
  have back {z : Fin n} (hz : z ∉ E) (m : z ∈ (r.collapse D E).ln x y) :
      z ∈ r.ln y p := by
    exact mem_ln.mpr fun h => mem_ln.mp m ((mixed sm hx hy hz).mpr ⟨p,hp,g.swap h⟩)
  by_cases sub : E ⊆ r.ln y p
  · have eq : (r.collapse D E).ln x y = r.ln y p := by
      ext z
      by_cases hz : z ∈ E
      · exact iff_of_true (inc z hz) (sub hz)
      refine ⟨back hz,fun m => mem_ln.mpr ?_⟩
      intro u
      obtain ⟨i,hi,v⟩ := (mixed sm hx hy hz).mp u
      have l := g.shift pq (g.indep (g.swap v)) (sub hi)
      rw [← l] at m
      exact mem_ln.mp m (g.swap v)
    rw [eq]
    exact .inside pq sub
  have eq : (r.collapse D E).ln x y = E ∪ r.pt y := by
    ext z
    by_cases hz : z ∈ E
    · exact iff_of_true (inc z hz) (mem_union_left _ hz)
    rw [mem_union,or_iff_right hz,mem_pt]
    constructor
    · intro m q
      apply sub
      intro i hi
      rw [← g.shift pq q (back hz m)]
      exact mem_ln.mpr fun u => mem_ln.mp m ((mixed sm hx hy hz).mpr ⟨i,hi,g.alt u⟩)
    intro h
    apply mem_ln.mpr
    intro u
    obtain ⟨i,hi,v⟩ := (mixed sm hx hy hz).mp u
    exact h (g.indep (g.rot v))
  rw [eq]
  exact .split y

theorem ln_out (g : r.Good D) (sm : E.card ≤ D) (hx : x ∉ E) (hy : y ∉ E)
    (q : r.Q x y) : Shape r E ((r.collapse D E).ln x y) := by
  have ext {z : Fin n} (hz : z ∉ E) : z ∈ (r.collapse D E).ln x y ↔ z ∈ r.ln x y := by
    rw [mem_ln,mem_ln,external sm hx hy hz]
  have inside {z : Fin n} (hz : z ∈ E) : z ∈ (r.collapse D E).ln x y ↔ E ⊆ r.ln x y := by
    rw [mem_ln]
    constructor
    · exact fun m i hi => mem_ln.mpr fun u =>
        m (flip g (swap g ((mixed sm hz hx hy).mpr ⟨i,hi,g.alt u⟩)))
    intro sub u
    obtain ⟨i,hi,v⟩ := (mixed sm hz hx hy).mp (swap g (flip g u))
    exact mem_ln.mp (sub hi) (g.rot v)
  by_cases sub : E ⊆ r.ln x y
  · have eq : (r.collapse D E).ln x y = r.ln x y := by
      ext z
      by_cases hz : z ∈ E
      · exact iff_of_true ((inside hz).mpr sub) (sub hz)
      exact ext hz
    rw [eq]
    exact .inside q sub
  have eq : (r.collapse D E).ln x y = r.ln x y \ E := by
    ext z
    by_cases hz : z ∈ E
    · rw [inside hz]
      simp [sub,hz]
    rw [mem_sdiff,and_iff_left hz]
    exact ext hz
  rw [eq]
  exact .outside q

theorem shape (g : r.Good D) (sm : E.card ≤ D) (wide : ∀ x, ∃ i ∈ E, r.Q x i)
    (q : (r.collapse D E).Q x y) : Shape r E ((r.collapse D E).ln x y) := by
  by_cases hx : x ∈ E
  · exact ln_mixed g sm wide hx (by simpa [collapse,hx] using q)
  by_cases hy : y ∈ E
  · have eq : (r.collapse D E).ln x y = (r.collapse D E).ln y x := by
      ext z
      rw [mem_ln,mem_ln]
      exact ⟨mt (swap g),mt (swap g)⟩
    rw [eq]
    exact ln_mixed g sm wide hy hx
  exact ln_out g sm hx hy (by simpa [collapse,hx,hy] using q)

theorem good (g : r.Good D) (sm : E.card ≤ D) (wide : ∀ x, ∃ i ∈ E, r.Q x i) :
    (r.collapse D E).Good D := by
  refine ⟨irr g,sym g,sep g,swap g,flip g,indep g sm,aug g sm wide,pcap g sm,?_⟩
  intro x y q
  generalize h : (r.collapse D E).ln x y = K
  have casesK : Shape r E K := h ▸ shape g sm wide q
  cases casesK with
  | inside hq _ => exact g.lcap hq
  | outside hq => exact (card_le_card sdiff_subset).trans (g.lcap hq)
  | split c =>
    have hu := card_union_le E (r.pt c)
    have hp := g.pcap c
    omega

end Collapse
end Rank
end Msverify.K3.LastEvent.Geo
