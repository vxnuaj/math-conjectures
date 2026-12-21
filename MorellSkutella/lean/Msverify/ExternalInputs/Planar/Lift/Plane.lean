/-
The parity condition on rotations survives deletion, insertion of stop
slots, and parallel replacement of an edge by any number of copies.
See Lift.md.
-/
import Msverify.ExternalInputs.Planar.Lift.Basic

namespace Msverify.Planar.Color.Lift

open Finset Classical

variable {V S T : Type*} {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {loc' : T → V} {ord' : T → ℕ} {mate' : T → T} {proj : T → Option S}
    (L : Lift loc ord mate loc' ord' mate' proj)
    [Fintype T] {c : T → ZMod 2} {x : T} {a : S}

/-- Project a marking by summing over copies. -/
noncomputable def push (proj : T → Option S) (c : T → ZMod 2) (a : S) : ZMod 2 :=
  ∑ y with proj y = some a, c y

include L

private theorem push_mate (hm : ∀ y, c (mate' y) = c y) (a : S) :
    push proj c (mate a) = push proj c a := by
  unfold push
  refine sum_bij' (fun y _ => mate' y) (fun y _ => mate' y) ?_ ?_
    (fun y _ => L.invol' y) (fun y _ => L.invol' y) (fun y _ => (hm y).symm)
  · intro y hy
    have h := L.paired (mem_filter.mp hy).2
    rw [L.invol] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, L.paired (mem_filter.mp hy).2⟩

variable [Fintype S] [DecidableEq V]

private theorem push_sum (hf : ∀ z, mate' z = z → c z = 0) (v : V) :
    ∑ a with loc a = v, push proj c a = ∑ x with loc' x = v, c x := by
  unfold push
  simp only [sum_filter (fun x => proj x = some _)]
  rw [sum_comm, sum_filter (fun x => loc' x = v)]
  apply sum_congr rfl
  intro y _
  cases hp : proj y with
  | none => simp [hf y (L.stop hp)]
  | some a => simp [L.same hp, sum_ite_eq]

/-- Within one fiber count only the copies preceding x. -/
noncomputable def earlier (ord' : T → ℕ) (proj : T → Option S)
    (c : T → ZMod 2) (a : S) (x : T) : ZMod 2 :=
  ∑ y with proj y = some a ∧ ord' y < ord' x, c y

private theorem preceding (hx : proj x = some a) (hf : ∀ z, mate' z = z → c z = 0)
    (b : V → ZMod 2) :
    before loc' ord' b c x =
      before loc ord b (push proj c) a + earlier ord' proj c a x := by
  unfold before earlier push
  rw [L.same hx, add_assoc]
  congr 1
  simp only [sum_filter (fun y => proj y = some _)]
  rw [sum_comm, sum_filter (fun y => loc' y = loc a ∧ ord' y < ord' x),
    sum_filter (fun y => proj y = some a ∧ ord' y < ord' x), ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  cases hp : proj y with
  | none => simp [hf y (L.stop hp)]
  | some d =>
    simp only [L.same hp, Option.some.injEq, sum_ite_eq, mem_filter, mem_univ, true_and]
    by_cases hd : loc d = loc a
    · rcases lt_trichotomy (ord d) (ord a) with h | h | h
      · have hne : d ≠ a := fun e => (ne_of_lt h) (congrArg ord e)
        simp [hd, hne, h, L.mono hp hx hd h]
      · have he := L.distinct hd h
        subst d
        simp
      · have hne : d ≠ a := fun e => (ne_of_lt h) (congrArg ord e.symm)
        simp [hd, hne, h.not_gt, (L.mono hx hp hd.symm h).not_gt]
    · have hne : d ≠ a := fun e => hd (congrArg loc e)
      simp [hd, hne]

omit [Fintype S] [DecidableEq V] in
private theorem reverse_sum (hx : proj x = some a) (hm : ∀ y, c (mate' y) = c y) :
    earlier ord' proj c (mate a) (mate' x) =
      ∑ y with proj y = some a ∧ ord' x < ord' y, c y := by
  unfold earlier
  refine sum_bij' (fun y _ => mate' y) (fun y _ => mate' y) ?_ ?_
    (fun y _ => L.invol' y) (fun y _ => L.invol' y) (fun y _ => (hm y).symm)
  · intro y hy
    obtain ⟨hp, hlt⟩ := (mem_filter.mp hy).2
    have h := L.paired hp
    have h' := L.rev hp (L.paired hx) hlt
    rw [L.invol] at h
    rw [L.invol'] at h'
    exact mem_filter.mpr ⟨mem_univ _, h, h'⟩
  · intro y hy
    obtain ⟨hp, hlt⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, L.paired hp, L.rev hx hp hlt⟩

omit [Fintype S] [DecidableEq V] in
private theorem split_sum (hx : proj x = some a) (hm : ∀ y, c (mate' y) = c y) :
    push proj c a = earlier ord' proj c a x + earlier ord' proj c (mate a) (mate' x) + c x := by
  rw [L.reverse_sum hx hm]
  have point : c x = ∑ y, if y = x then c y else 0 := by simp
  unfold push earlier
  conv => rhs; arg 2; rw [point]
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : proj y = some a
  · rcases lt_trichotomy (ord' y) (ord' x) with h | h | h
    · have ne : y ≠ x := fun e => (ne_of_lt h) (congrArg ord' e)
      simp [hy, h, ne, h.not_gt]
    · have he := L.distinct' ((L.same hy).trans (L.same hx).symm) h
      simp [he, hx]
    · have ne : y ≠ x := fun e => (ne_of_lt h) (congrArg ord' e.symm)
      simp [hy, h, ne, h.not_gt]
  · have ne : y ≠ x := fun e => hy (e.symm ▸ hx)
    simp [hy, ne]

omit L in
private theorem glue : ∀ b d f g t : ZMod 2, b = d + (f + g + t) → b + f = d + g + t := by
  decide

/-- The original base colors also work on the expanded rotations. -/
theorem plane (h : Plane loc ord mate) : Plane loc' ord' mate' := by
  intro c hm hf he
  obtain ⟨b, hb⟩ := h (push proj c) (L.push_mate hm)
    (fun a ha => (L.free a ha).elim) (fun v => (L.push_sum hf v).trans (he v))
  refine ⟨b, fun x => ?_⟩
  cases hx : proj x with
  | none => rw [L.stop hx, hf x (L.stop hx), add_zero]
  | some a =>
    rw [L.preceding hx hf b, L.preceding (L.paired hx) hf b]
    apply glue
    rw [hb a, L.split_sum hx hm]

end Msverify.Planar.Color.Lift
