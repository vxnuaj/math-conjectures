/- Small events that meet at most one old point. -/
import Msverify.K3.Independent.RankGeoMoves

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B B' L L' : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}

namespace Rank

/-- If all slots in the event are parallel we keep the old rank. This includes the empty event. -/
theorem thin (g : r.Good D) (hd : b < D) (sm : E.card ≤ D)
    (h : ∀ x ∈ E, ∀ y ∈ E, ¬ r.Q x y) : Next D b E r r := by
  have m : r.Advances r D E := by
    intro x y z u
    refine ⟨?_,x,y,z,.inl rfl,.inl rfl,.inl rfl,u⟩
    rw [Count,if_pos sm]
    exact ⟨fun hx hy => h x hx y hy (g.indep u),
      fun hx hz => h x hx z hz (g.indep (g.flip u)),
      fun hy hz => h y hy z hz (g.indep (g.rot u))⟩
  refine ⟨g,m,?_,?_⟩
  · intro T F S old new B pt
    by_cases sub : E ⊆ B
    · refine .inside sub (by rwa [old.2.1]) ?_
      rw [old.1,new.1]
      exact fun _ _ _ _ _ _ u => u
    refine m.outside g old new ?_ pt (Subset.refl _) subset_union_left sub
    apply disjoint_left.mpr
    intro x hx xb
    apply sub
    intro y hy
    obtain ⟨_,w,rfl⟩ := pt
    exact mem_pt.mpr (g.pp (mem_pt.mp xb) (h x hx y hy))
  intro T F S old new L ln
  by_cases sub : E ⊆ L
  · exact m.lineInside old new hd (by omega) sub ln
  refine m.lineOutside g old new ?_ ln (Subset.refl _)
  apply disjoint_left.mpr
  intro x hx xl
  apply sub
  intro y hy
  obtain ⟨_,a,c,_,rfl⟩ := ln
  apply mem_ln.mpr
  intro u
  exact mem_ln.mp xl (g.rot (g.replace (g.alt u) (h y hy x hx)))

end Rank
end Msverify.K3.LastEvent.Geo
