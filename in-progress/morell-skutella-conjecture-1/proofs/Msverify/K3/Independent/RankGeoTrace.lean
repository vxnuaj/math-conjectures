/- Forward tracing through small events, including the disappearing line. -/
import Msverify.K3.Independent.RankGeoSmall

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B B' L L' : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}

namespace Rank

private theorem change_first (hx : x ∈ E) (hw : w ∈ E)
    (h : Ends D b T (S ++ [E]) ![x,y,z]) : Ends D b T (S ++ [E]) ![w,y,z] := by
  obtain ⟨p,i,j,k,a,c,d,v⟩ := ends_step.mp h
  refine ends_step.mpr ⟨?_,i,j,k,.inr ⟨hw,exchange_within hx a⟩,c,d,v⟩
  simp only [Pass.iff,if_pos hx,if_pos hw] at p ⊢
  exact p

private theorem change_second (hy : y ∈ E) (hw : w ∈ E)
    (h : Ends D b T (S ++ [E]) ![x,y,z]) : Ends D b T (S ++ [E]) ![x,w,z] := by
  obtain ⟨p,i,j,k,a,c,d,v⟩ := ends_step.mp h
  refine ends_step.mpr ⟨?_,i,j,k,a,.inr ⟨hw,exchange_within hy c⟩,d,v⟩
  simp only [Pass.iff,if_pos hy,if_pos hw] at p ⊢
  exact p

private theorem change_last (hz : z ∈ E) (hw : w ∈ E)
    (h : Ends D b T (S ++ [E]) ![x,y,z]) : Ends D b T (S ++ [E]) ![x,y,w] := by
  obtain ⟨p,i,j,k,a,c,d,v⟩ := ends_step.mp h
  refine ends_step.mpr ⟨?_,i,j,k,a,c,.inr ⟨hw,exchange_within hz d⟩,v⟩
  simp only [Pass.iff,if_pos hz,if_pos hw] at p ⊢
  exact p

namespace Collapse

theorem point (g : r.Good D) (wide : ∀ x, ∃ i ∈ E, r.Q x i)
    (old : r.At F D b S) (new : (r.collapse D E).At F D b (S ++ [E]))
    (pt : (r.collapse D E).Point b B) : PointCase D b T F B (S ++ [E]) := by
  obtain ⟨hb,x,rfl⟩ := pt
  by_cases hx : x ∈ E
  · rw [pt_in _ _ hx]
    apply PointCase.stop
    intro z hz k hk a _ o _
    exact ⟨fun h => Or.imp (change_last hz hk) (change_last hz hk) h,
      fun h => Or.imp (change_first hz hk) (change_second hz hk) h⟩
  rw [pt_out _ _ hx] at hb ⊢
  have m : (r.collapse D E).Advances r D E := fun h => h
  refine m.outside g old new ?_ (B':=r.pt x) ⟨hb.trans_le (card_le_card sdiff_subset),x,rfl⟩
    sdiff_subset ?_ ?_
  · exact disjoint_left.mpr fun _ he h => (mem_sdiff.mp h).2 he
  · intro y hy
    by_cases e : y ∈ E
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,e⟩)
  obtain ⟨i,hi,q⟩ := wide x
  exact fun h => mem_pt.mp (h hi) q

theorem split (g : r.Good D) (sm : E.card ≤ D)
    (old : r.At F D b S) (new : (r.collapse D E).At F D b (S ++ [E]))
    (lo : D+b < (E ∪ r.pt w).card) : LineCase D b T F (E ∪ r.pt w) (S ++ [E]) := by
  have big : b < (r.pt w).card := by
    have := card_union_le E (r.pt w)
    omega
  have later : r.Point b (r.pt w) := ⟨big,w,rfl⟩
  refine .split rfl sm (by rwa [old.2.1]) ?_
  intro x hx y hy z hz u
  rw [new.1] at u
  change r.Move D E x y z at u
  have no : z ∉ E := fun h => hz (mem_union_left _ h)
  obtain ⟨ct,i,j,k,a,c,d,v⟩ := u
  rw [Count,if_pos sm] at ct
  obtain rfl := exchange_fixed no d
  rw [old.1]
  by_cases ex : x ∈ E
  · have ey := ct.1 ex
    have yw := (mem_union.mp hy).resolve_left ey
    obtain rfl := exchange_fixed ey c
    exact ⟨y,yw,i,mem_sdiff.mpr ⟨exchange_within ex a,
      fun h => g.in_pt later h yw (g.indep v)⟩,ey,g.swap v,.inl ⟨ex,rfl⟩⟩
  have xw := (mem_union.mp hx).resolve_left ex
  obtain rfl := exchange_fixed ex a
  have ey : y ∈ E := by
    by_contra h
    obtain rfl := exchange_fixed h c
    exact g.in_pt later xw ((mem_union.mp hy).resolve_left h) (g.indep v)
  exact ⟨x,xw,j,mem_sdiff.mpr ⟨exchange_within ey c,
    fun h => g.in_pt later xw h (g.indep v)⟩,ex,v,.inr ⟨ey,rfl⟩⟩

theorem line (g : r.Good D) (hd : b < D) (sm : E.card ≤ D) (wide : ∀ x, ∃ i ∈ E, r.Q x i)
    (old : r.At F D b S) (new : (r.collapse D E).At F D b (S ++ [E]))
    (ln : (r.collapse D E).Line D b L) : LineCase D b T F L (S ++ [E]) := by
  obtain ⟨lo,x,y,q,e⟩ := ln
  have casesL : Shape r E L := e.symm ▸ shape g sm wide q
  have m : (r.collapse D E).Advances r D E := fun h => h
  cases casesL with
  | inside h sub => exact m.lineInside old new hd (by omega) sub ⟨lo,_,_,h,rfl⟩
  | @outside a c h =>
    exact m.lineOutside g old new (disjoint_left.mpr fun _ he hh => (mem_sdiff.mp hh).2 he)
      ⟨lo.trans_le (card_le_card sdiff_subset),a,c,h,rfl⟩ sdiff_subset
  | split c => exact split g sm old new lo

end Collapse
end Rank

theorem small (hd : b < D) (g : r.Good D) (sm : E.card ≤ D) : ∃ r', Next D b E r r' := by
  by_cases h : ∀ x ∈ E, ∀ y ∈ E, ¬ r.Q x y
  · exact ⟨r,Rank.thin g hd sm h⟩
  push Not at h
  obtain ⟨x,hx,y,hy,q⟩ := h
  have wide (z : Fin n) : ∃ i ∈ E, r.Q z i :=
    (g.sep (z:=z) q).elim (fun a => ⟨x,hx,g.sym a⟩) (fun a => ⟨y,hy,a⟩)
  exact ⟨r.collapse D E,Rank.Collapse.good g sm wide,fun u => u,
    fun {_ _ _} old new {_} h => Rank.Collapse.point g wide old new h,
    fun {_ _ _} old new {_} h => Rank.Collapse.line g hd sm wide old new h⟩

end Msverify.K3.LastEvent.Geo
