/-
Paths on slots and the parity contribution of a single prefix.
-/
import Msverify.ExternalInputs.Planar.Color.Basic

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*} [LinearOrder J]
    {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)

theorem two : (1 : ZMod 2) + 1 = 0 := by decide

namespace Paths

variable {u v w : V} {i j : J}

/-- One step on the path numbered j. -/
def Step (j : J) (u v : V) : Prop :=
  P.vis u j ∧ u ≠ dest j ∧ loc (mate (P.out u j)) = v

abbrev Segment (j : J) := Relation.ReflTransGen (P.Step j)

theorem step_data (h : P.Step j u w) :
    P.rank u < P.rank w ∧ P.vis w j ∧ w ≠ s ∧ mate (P.out u j) = P.inn w j := by
  rw [← h.2.2]
  exact P.next h.1 h.2.1

theorem step_prev (hv : P.vis v j) (h : v ≠ s) : ∃ u, P.Step j u v := by
  obtain ⟨u, hu, hn, he⟩ := P.prev hv h
  exact ⟨u, hu, hn, by rw [he, P.inLoc hv h]⟩

theorem segment_rank (h : P.Segment j u v) : P.rank u ≤ P.rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (P.step_data e).1.le

theorem from_source (hv : P.vis v j) : P.Segment j s v := by
  induction v using (measure P.rank).wf.induction with
  | h v ih =>
    by_cases hs : v = s
    · rw [hs]
    obtain ⟨u, e⟩ := P.step_prev hv hs
    exact (ih u (P.step_data e).1 e.1).tail e

theorem step_segment (e : P.Step j u w) :
    P.Segment j w v ↔ P.Segment j u v ∧ u ≠ v := by
  constructor
  · intro h
    exact ⟨h.head e, fun huv =>
      (lt_irrefl (P.rank v)) (by
        have := lt_of_lt_of_le (P.step_data e).1 (P.segment_rank h)
        rwa [huv] at this)⟩
  · rintro ⟨h, hn⟩
    obtain ⟨z, h', hz⟩ := h.cases_head.resolve_left hn
    rwa [← e.2.2, h'.2.2]

theorem to_stop (hv : P.vis v j) : P.Segment j v (dest j) := by
  induction v using (measure P.rank).wf.induction with
  | h v ih =>
    by_cases hs : v = s
    · rw [hs]; exact P.from_source (P.dst _)
    obtain ⟨u, e⟩ := P.step_prev hv hs
    exact (P.step_segment e).mpr ⟨ih u (P.step_data e).1 e.1, e.2.1⟩

theorem out_ne_in (hi : P.vis v i) (hj : P.vis v j) (hs : v ≠ s) :
    P.out v i ≠ P.inn v j := by
  intro he
  have hij := congrArg P.tag he
  rw [P.outTag hi, P.inTag hj hs] at hij
  subst i
  exact P.different hj hs he.symm

theorem out_inj (hi : P.vis v i) (hj : P.vis v j) (e : P.out v i = P.out v j) :
    i = j := (P.outTag hi).symm.trans ((congrArg P.tag e).trans (P.outTag hj))

theorem ord_out_inj (hi : P.vis v i) (hj : P.vis v j)
    (e : ord (P.out v i) = ord (P.out v j)) : i = j :=
  P.out_inj hi hj (P.distinct ((P.outLoc hi).trans (P.outLoc hj).symm) e)

open Classical in
/-- Mark the slots of path i strictly up to its departure at v.
The arrival at v is included. -/
noncomputable def stripe (v : V) (i : J) (z : S) : ZMod 2 :=
  if P.tag z = i ∧ P.Segment i (loc z) v ∧ z ≠ P.out v i then 1 else 0

theorem stripe_out (hi : P.vis v i) (hj : P.vis u j) :
    P.stripe v i (P.out u j) = by
      classical exact if j = i ∧ P.Segment i u v ∧ u ≠ v then 1 else 0 := by
  classical
  unfold stripe
  rw [P.outTag hj, P.outLoc hj]
  by_cases h : j = i
  · subst j
    by_cases hu : u = v
    · subst u; simp
    have hn : P.out u i ≠ P.out v i := fun h =>
      hu ((P.outLoc hj).symm.trans ((congrArg loc h).trans (P.outLoc hi)))
    simp [hu, hn]
  · simp [h]

theorem stripe_in (hi : P.vis v i) (hj : P.vis u j) (hs : u ≠ s) :
    P.stripe v i (P.inn u j) = by
      classical exact if j = i ∧ P.Segment i u v then 1 else 0 := by
  classical
  unfold stripe
  rw [P.inTag hj hs, P.inLoc hj hs]
  have hn : P.inn u j ≠ P.out v i := by
    intro h
    have hu : u = v := (P.inLoc hj hs).symm.trans ((congrArg loc h).trans (P.outLoc hi))
    subst u
    exact P.out_ne_in hi hj hs h.symm
  simp [hn]

theorem stripe_step (hi : P.vis v i) (e : P.Step j u w) :
    P.stripe v i (P.inn w j) = P.stripe v i (P.out u j) := by
  classical
  obtain ⟨_, hw, hs, _⟩ := P.step_data e
  rw [P.stripe_in hi hw hs, P.stripe_out hi e.1]
  by_cases h : j = i
  · subst j; simp [P.step_segment e]
  · simp [h]

theorem stripe_stop (hi : P.vis v i) (j : J) :
    P.stripe v i (P.out (dest j) j) = 0 := by
  classical
  rw [P.stripe_out hi (P.dst j)]
  split
  · rename_i h
    rcases h with ⟨rfl, he, hn⟩
    obtain ⟨_, hs, _⟩ := he.cases_head.resolve_left hn
    exact (hs.2.1 rfl).elim
  · rfl

theorem stripe_mate (hi : P.vis v i) (z : S) :
    P.stripe v i (mate z) = P.stripe v i z := by
  rcases P.cover z with ⟨hz, he | ⟨hs, he⟩⟩
  · conv => lhs; arg 4; arg 1; rw [he]
    by_cases hd : loc z = dest (P.tag z)
    · rw [hd, P.stop, ← hd, ← he]
    have e : P.Step (P.tag z) (loc z) (loc (mate (P.out (loc z) (P.tag z)))) :=
      ⟨hz, hd, rfl⟩
    exact ((congrArg (P.stripe v i) (P.step_data e).2.2.2).trans
      (P.stripe_step hi e)).trans (congrArg _ he.symm)
  · obtain ⟨_, e⟩ := P.step_prev hz hs
    have h := (P.step_data e).2.2.2.trans he.symm
    rw [← h, P.invol]
    exact (P.stripe_step hi e).symm.trans (congrArg _ (P.step_data e).2.2.2.symm)

theorem stripe_fixed (hi : P.vis v i) {z : S} (hz : mate z = z) :
    P.stripe v i z = 0 := by
  rcases P.cover z with ⟨hv, he | ⟨hs, he⟩⟩
  · by_cases hd : loc z = dest (P.tag z)
    · exact (congrArg (P.stripe v i) (he.trans (congrArg (fun u => P.out u (P.tag z)) hd))).trans
        (P.stripe_stop hi _)
    have h := (P.next hv hd).1
    rw [← he, hz] at h
    exact (lt_irrefl _ h).elim
  · obtain ⟨_, e⟩ := P.step_prev hv hs
    have h := (P.step_data e).2.2.2.trans he.symm
    have h' := P.invol.injective (h.trans hz.symm)
    have h'' := (P.outLoc e.1).symm.trans (congrArg loc h')
    exact (ne_of_lt (P.step_data e).1 (congrArg P.rank h'')).elim

end Paths
end Msverify.Planar.Color
