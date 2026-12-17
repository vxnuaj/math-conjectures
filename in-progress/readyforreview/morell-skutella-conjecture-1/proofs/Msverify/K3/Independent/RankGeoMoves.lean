/- Count tests, moves and trace cases shared by the event updates. -/
import Msverify.K3.Independent.RankGeoLemmas

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B B' L L' : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}

namespace Rank

theorem exchange_fixed (h : x ∉ E) (a : Exchange E x y) : x = y :=
  a.resolve_right (fun p => h p.1)

theorem exchange_within (h : x ∈ E) (a : Exchange E x y) : y ∈ E :=
  a.elim (fun e => e ▸ h) And.right

theorem exchange_sub (sub : E ⊆ B) (h : x ∈ B) (a : Exchange E x y) : y ∈ B :=
  a.elim (fun e => e ▸ h) (fun p => sub p.2)

theorem Good.in_pt (g : r.Good D) (pt : r.Point b B) (hx : x ∈ B) (hy : y ∈ B) : ¬ r.Q x y := by
  obtain ⟨_,a,rfl⟩ := pt
  rwa [← g.pt_eq hx, mem_pt] at hy

theorem Good.in_ln (g : r.Good D) (ln : r.Line D b L)
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) : ¬ r.U x y z := by
  obtain ⟨_,a,c,ac,rfl⟩ := ln
  intro h
  rw [← g.ln_eq ac hx hy (g.indep h)] at hz
  exact mem_ln.mp hz h

theorem Good.line_cap (g : r.Good D) (ln : r.Line D b L) : L.card ≤ 2*D := by
  obtain ⟨_,a,c,ac,rfl⟩ := ln
  exact g.lcap ac

theorem Count.swap (ct : Count D E x y z) : Count D E y x z := by
  unfold Count at *
  split at ct <;> simp only [*, if_true, if_false] <;> tauto

theorem Count.flip (ct : Count D E x y z) : Count D E x z y := by
  unfold Count at *
  split at ct <;> simp only [*, if_true, if_false] <;> tauto

theorem Count.pass (ct : Count D E x y z) (hd : b < D) (hi : E.card ≤ D+b) : Pass D b E x y z := by
  rw [Pass.iff,abs_le]
  unfold Count at ct
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> by_cases hz : z ∈ E <;>
    simp [hx,hy,hz] at ct ⊢ <;> omega

theorem Advances.label (m : r'.Advances r D E) (lab : r.Label D b T S)
    (hd : b < D) (hi : E.card ≤ D+b) : r'.Label D b T (S ++ [E]) := by
  intro x y z u
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := m u
  rcases lab v with h | h | h
  · exact .inl (h.back (ct.pass hd hi) a c d)
  · exact .inr (.inl (h.back (ct.flip.pass hd hi) a d c))
  exact .inr (.inr (h.back (ct.swap.flip.pass hd hi) c d a))

namespace Advances

variable (m : r'.Advances r D E) (g : r.Good D)
    (old : r.At F D b S) (new : r'.At F D b (S ++ [E]))
include m g old new

theorem outside (dis : Disjoint E B) (later : r.Point b B')
    (ext : B ⊆ B') (sub : B' ⊆ B ∪ E) (out : ¬ E ⊆ B') : PointCase D b T F B (S ++ [E]) := by
  refine .outside dis ?_ ext sub out ?_
  · rw [old.2.1]
    exact later
  intro z hz a _ o _ u
  rw [new.1] at u
  have no : z ∉ E := disjoint_left.mp dis.symm hz
  obtain ⟨ct,k,i,j,e,c,d,v⟩ := m u
  obtain rfl := exchange_fixed no e
  refine ⟨?_,?_,i,fun h => g.in_pt later (ext hz) h (g.indep v),
    j,fun h => g.in_pt later (ext hz) h (g.indep (g.flip v)),c,d,?_⟩
  · intro mid
    rw [Count,if_neg mid.not_ge] at ct
    exact ct.1.resolve_left no
  · intro ha ho
    by_contra! small
    rw [Count,if_pos small] at ct
    exact ct.2.2 ha ho
  rwa [old.1]

theorem pivot (dis : Disjoint E B) (mid : D < E.card) (later : r.Line D b (B ∪ E))
    (all : ∀ k ∈ B, ∀ c ∈ E, ∀ v ∉ B ∪ E, r'.U k c v) :
    PointCase D b T F B (S ++ [E]) := by
  refine .pivot dis mid ?_ (g.line_cap later) ?_ ?_
  · rw [old.2.2]
    exact later
  · rw [new.1]
    exact all
  intro z hz a _ o _ u
  rw [new.1] at u
  obtain ⟨ct,k,i,j,e,c,d,v⟩ := m u
  have no : z ∉ E := disjoint_left.mp dis.symm hz
  obtain rfl := exchange_fixed no e
  refine ⟨?_,i,j,c,d,?_⟩
  · rw [Count,if_neg mid.not_ge] at ct
    have bad (ha : a ∈ E) (ho : o ∈ E) : False :=
      g.in_ln later (mem_union_left _ hz)
        (mem_union_right _ (exchange_within ha c)) (mem_union_right _ (exchange_within ho d)) v
    exact (ct.1.resolve_left no).elim (fun ha => .inl ⟨ha,bad ha⟩)
      (fun ho => .inr ⟨ho,fun ha => bad ha ho⟩)
  rwa [old.1]

omit g in
theorem lineInside (hd : b < D) (hi : E.card ≤ D+b) (sub : E ⊆ L) (later : r.Line D b L) :
    LineCase D b T F L (S ++ [E]) := by
  refine .inside sub ?_ ?_
  · rw [old.2.2]
    exact later
  intro x hx y hy z hz u
  rw [new.1] at u
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := m u
  obtain rfl := exchange_fixed (fun h => hz (sub h)) d
  exact ⟨ct.pass hd hi,i,exchange_sub sub hx a,j,exchange_sub sub hy c,a,c,by rwa [old.1]⟩

theorem lineOutside (dis : Disjoint E L) (later : r.Line D b L') (ext : L ⊆ L') :
    LineCase D b T F L (S ++ [E]) := by
  refine .outside dis ?_ ext ?_
  · rw [old.2.2]
    exact later
  intro x hx y hy z hz u
  rw [new.1] at u
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := m u
  obtain rfl := exchange_fixed (disjoint_left.mp dis.symm hx) a
  obtain rfl := exchange_fixed (disjoint_left.mp dis.symm hy) c
  exact ⟨k,fun hk => g.in_ln later (ext hx) (ext hy) hk v,d,by rwa [old.1]⟩

end Advances
end Rank
end Msverify.K3.LastEvent.Geo
