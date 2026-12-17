/- Elementary consequences of the incidence axioms. -/
import Msverify.K3.Independent.RankGeoBase

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B L : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}

namespace Rank

namespace Good

theorem rot (g : r.Good D) (h : r.U x y z) : r.U y z x := g.flip (g.swap h)
theorem rev (g : r.Good D) (h : r.U x y z) : r.U z y x := g.swap (g.rot h)
theorem alt (g : r.Good D) (h : r.U x y z) : r.U z x y := g.swap (g.flip h)
theorem pq (g : r.Good D) (h : ¬ r.Q x y) : ¬ r.Q y x := fun h' => h (g.sym h')
theorem qs (g : r.Good D) (h : r.Q x y) (hw : ¬ r.Q x w) : r.Q w y :=
  (g.sep h).resolve_left hw
theorem pp (g : r.Good D) (h : ¬ r.Q x y) (k : ¬ r.Q y w) : ¬ r.Q x w :=
  fun hh => k (g.qs hh h)

theorem replace (g : r.Good D) (h : r.U x y z) (hw : ¬ r.Q x w) : r.U w y z := by
  have yw := g.sym (g.qs (g.indep h) hw)
  rcases g.aug (g.rot h) yw with a|a
  · exact g.alt a
  exact (hw (g.indep (g.rev a))).elim

theorem self_pt (g : r.Good D) (x : Fin n) : x ∈ r.pt x := mem_pt.mpr (g.irrefl _)

theorem pt_eq (g : r.Good D) (h : y ∈ r.pt x) : r.pt y = r.pt x := by
  ext z
  simp only [mem_pt] at *
  exact ⟨g.pp h, g.pp (g.pq h)⟩

theorem self_ln (g : r.Good D) (x y : Fin n) : x ∈ r.ln x y :=
  mem_ln.mpr fun h => g.irrefl x (g.indep (g.flip h))

theorem right_ln (g : r.Good D) (x y : Fin n) : y ∈ r.ln x y :=
  mem_ln.mpr fun h => g.irrefl y (g.indep (g.rot h))

theorem ln_sym (g : r.Good D) (x y : Fin n) : r.ln x y = r.ln y x := by
  ext z
  simp only [mem_ln]
  exact ⟨mt g.swap, mt g.swap⟩

theorem shift (g : r.Good D) (h : r.Q x y) (q : r.Q x z) (m : z ∈ r.ln x y) :
    r.ln x z = r.ln x y := by
  ext w
  simp only [mem_ln] at *
  exact ⟨fun a u => a ((g.aug u q).resolve_left m),
    fun a u => a ((g.aug u h).resolve_left (mt g.flip m))⟩

theorem ln_eq (g : r.Good D) {a c : Fin n} (q : r.Q x y)
    (ha : a ∈ r.ln x y) (hc : c ∈ r.ln x y) (p : r.Q a c) : r.ln a c = r.ln x y := by
  have aux {i j : Fin n} (h : r.Q i j) (ha : a ∈ r.ln i j) (hc : c ∈ r.ln i j)
      (q : r.Q i a) : r.ln a c = r.ln i j := by
    have eq := (g.ln_sym a i).trans (g.shift h q ha)
    rw [← eq] at hc
    exact (g.shift (g.sym q) p hc).trans eq
  rcases g.sep (z:=a) q with h|h
  · exact aux q ha hc h
  rw [g.ln_sym x y] at ha hc ⊢
  exact aux (g.sym q) ha hc (g.sym h)

theorem exists_Q (g : r.Good D) (h : D < E.card) (x : Fin n) :
    ∃ y ∈ E, r.Q x y := by
  by_contra! hh
  have sub : E ⊆ r.pt x := fun y hy => mem_pt.mpr (hh y hy)
  exact h.not_ge ((card_le_card sub).trans (g.pcap _))

theorem two (g : r.Good D) (h : D < E.card) : ∃ x ∈ E, ∃ y ∈ E, r.Q x y := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le D |>.trans_lt h)
  exact ⟨x,hx,g.exists_Q h x⟩

end Good

end Rank
end Msverify.K3.LastEvent.Geo
