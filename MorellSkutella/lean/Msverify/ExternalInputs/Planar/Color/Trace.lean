/-
Two path prefixes define an even marking, and a plane rotation
supplies its two corner colors. Noncrossing determines when a
third path can change color.
-/
import Msverify.ExternalInputs.Planar.Color.Corners

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*} [LinearOrder J]
    {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)

open Classical

namespace Paths

/-- The parity sum of the marks on the two prefixes. -/
noncomputable def ink (v : V) (p q : J) (z : S) : ZMod 2 :=
  P.stripe v p z + P.stripe v q z

/-- Slots strictly between the two departures in the target rotation. -/
def gap (v : V) (p q : J) (z : S) : Prop :=
  Between (ord (P.out v p)) (ord (P.out v q)) (ord z)

variable [Fintype S] [DecidableEq V]

structure Trace (v : V) (p q : J) where
  hp : P.vis v p
  hq : P.vis v q
  hn : p ≠ q
  hs : v ≠ s
  b : V → ZMod 2
  along : ∀ z, before loc ord b (P.ink v p q) z =
    before loc ord b (P.ink v p q) (mate z) + P.ink v p q z

variable {u v w : V} {p q j : J}

theorem trace_exists (h : Plane loc ord mate) (hp : P.vis v p) (hq : P.vis v q)
    (hn : p ≠ q) (hs : v ≠ s) : Nonempty (P.Trace v p q) := by
  have hm (z : S) : P.ink v p q (mate z) = P.ink v p q z := by
    rw [ink, ink, P.stripe_mate hp, P.stripe_mate hq]
  have hf (z : S) (hz : mate z = z) : P.ink v p q z = 0 := by
    rw [ink, P.stripe_fixed hp hz, P.stripe_fixed hq hz, add_zero]
  have he (u : V) : ∑ z with loc z = u, P.ink v p q z = 0 := by
    simp only [ink, sum_add_distrib, P.stripe_parity hp, P.stripe_parity hq]
    unfold bit
    split <;> split <;> simp [two]
  obtain ⟨b, hb⟩ := h _ hm hf he
  exact ⟨hp, hq, hn, hs, b, hb⟩

namespace Trace

variable {P} (D : P.Trace v p q)

noncomputable def color (z : S) := before loc ord D.b (P.ink v p q) z
noncomputable def start (j : J) := D.color (P.out s j)
noncomputable def finish (j : J) := D.color (P.out (dest j) j)

theorem color_eq (z : S) :
    D.color z = D.b (loc z) + (P.partialSum v p z + P.partialSum v q z) := by
  simp only [color, before, ink, sum_add_distrib, partialSum]

theorem start_eq (j : J) : D.start j = D.b s + (bit (p < j) + bit (q < j)) := by
  rw [start, D.color_eq, P.outLoc (P.src j), P.source_sum D.hp D.hs, P.source_sum D.hq D.hs]

theorem travel (hp : p ≠ j) (hq : q ≠ j) (e : P.Step j u w) :
    D.color (P.out u j) = D.color (P.inn w j) := by
  have h : P.ink v p q (P.out u j) = 0 := by
    simp [ink, stripe, P.outTag e.1, Ne.symm hp, Ne.symm hq]
  have ha := D.along (P.out u j)
  rw [h, add_zero, (P.step_data e).2.2.2] at ha
  exact ha

private theorem adjust (hp : p ≠ j) (hq : q ≠ j) (hu : P.vis u j) (hs : u ≠ s) :
    let a := fun z => bit (u = v ∧ ord (P.out u p) < ord z) +
      bit (u = v ∧ ord (P.out u q) < ord z)
    D.color (P.inn u j) + a (P.inn u j) =
      D.color (P.out u j) + a (P.out u j) := by
  dsimp only
  rw [D.color_eq, D.color_eq, P.inLoc hu hs, P.outLoc hu, add_assoc (D.b u), add_assoc (D.b u),
      add_add_add_comm (P.partialSum _ _ _) (P.partialSum _ _ _),
      P.partial_noncross D.hp hu hs hp, P.partial_noncross D.hq hu hs hq,
      add_add_add_comm (P.partialSum _ _ _) _ (P.partialSum _ _ _)]

theorem through (hp : p ≠ j) (hq : q ≠ j) (hu : P.vis u j) (hs : u ≠ s)
    (hin : u = v → ¬P.gap v p q (P.inn u j)) :
    D.color (P.inn u j) = D.color (P.out u j) +
      bit (u = v ∧ P.gap v p q (P.out u j)) := by
  have h := D.adjust hp hq hu hs
  dsimp only at h
  by_cases he : u = v
  · subst u
    have h₁ {i : J} (hi : P.vis v i) : ord (P.out v i) ≠ ord (P.inn v j) :=
      fun h => P.out_ne_in hi hu hs
        (P.distinct ((P.outLoc hi).trans (P.inLoc hu hs).symm) h)
    have h₂ {i : J} (hi : P.vis v i) (hn : i ≠ j) :
        ord (P.out v i) ≠ ord (P.out v j) := fun h => hn (P.ord_out_inj hi hu h)
    simp only [true_and, bit_between (h₁ D.hp) (h₁ D.hq),
      bit_between (h₂ D.hp hp) (h₂ D.hq hq)] at h
    change D.color (P.inn v j) + bit (P.gap v p q (P.inn v j)) = _ at h
    rw [bit_false (hin rfl), add_zero] at h
    simpa only [true_and, gap] using h
  · simpa [he] using h

theorem late {z : S} (hz : P.rank v < P.rank (loc z)) :
    D.color z = D.b (loc z) := by
  have off (i : J) : P.partialSum v i z = 0 := by
    unfold partialSum
    apply sum_eq_zero
    intro y hy
    have h := (mem_filter.mp hy).2.1
    unfold stripe
    exact if_neg fun he => not_le.mpr hz (h ▸ P.segment_rank he.2.1)
  rw [D.color_eq, off, off, add_zero, add_zero]

theorem downstream (e : P.Step j v w) : D.finish j = D.b w := by
  have h := (P.step_data e).1
  have lateEq : ∀ ⦃u⦄, P.Segment j w u → D.b u = D.b w := by
    intro u hu
    induction hu with
    | refl => rfl
    | @tail x y hseg step ih =>
      have h₁ := lt_of_lt_of_le h (P.segment_rank hseg)
      have h₂ := h₁.trans (P.step_data step).1
      have ho : P.rank v < P.rank (loc (P.out x j)) := by rw [P.outLoc step.1]; exact h₁
      have hm : P.rank v < P.rank (loc (mate (P.out x j))) := by rw [step.2.2]; exact h₂
      have hzero (i : J) : P.stripe v i (P.out x j) = 0 :=
        if_neg fun he => (not_le.mpr ho) (P.segment_rank he.2.1)
      have ht : D.color (P.out x j) =
          D.color (mate (P.out x j)) + P.ink v p q (P.out x j) := D.along _
      rw [D.late ho, D.late hm, ink, hzero, hzero, add_zero, add_zero, P.outLoc step.1,
          step.2.2] at ht
      exact ht.symm.trans ih
  have ht := P.to_stop (P.step_data e).2.1
  unfold finish
  rw [D.late (by rw [P.outLoc (P.dst _)]; exact lt_of_lt_of_le h (P.segment_rank ht)),
    P.outLoc (P.dst _), lateEq ht]

end Trace
end Paths
end Msverify.Planar.Color
