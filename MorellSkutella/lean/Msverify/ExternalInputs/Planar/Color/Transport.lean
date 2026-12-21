/-
Transport from source to stop, including the one exceptional step at the
target of the two marked prefixes.
-/
import Msverify.ExternalInputs.Planar.Color.Trace

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*} [LinearOrder J]
    {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)

namespace Paths.Trace

variable [Fintype S] [DecidableEq V] {P} {u v w : V} {p q i j : J}
    (D : P.Trace v p q)

/-- An unmarked contiguous block has a single preceding color.
We need the case of the stop slots at a destination. -/
private theorem stop_le (he : dest i = dest j)
    (ho : ord (P.out (dest i) i) ≤ ord (P.out (dest j) j)) :
    D.finish i = D.finish j := by
  unfold finish color before
  rw [P.outLoc (P.dst i), P.outLoc (P.dst j), he]
  rw [he] at ho
  congr 1
  apply sum_subset
  · intro z hz
    have h := mem_filter.mp hz
    exact mem_filter.mpr ⟨h.1, h.2.1, h.2.2.trans_le ho⟩
  · intro z hz hnot
    have ⟨hl, hub⟩ := (mem_filter.mp hz).2
    have hlb : ord (P.out (dest j) i) ≤ ord z :=
      le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_univ _, hl, h⟩)
    have hi : P.vis (dest j) i := he ▸ P.dst i
    have hs : ∃ k, dest k = dest j ∧ P.out (dest j) k = z := by
      rcases hlb.eq_or_lt with e | h
      · exact ⟨i, he, P.distinct ((P.outLoc hi).trans hl.symm) e⟩
      exact P.stops _ ⟨i, he, rfl⟩ ⟨j, rfl, rfl⟩ hl
        ⟨lt_of_le_of_lt (min_le_left _ _) h, hub.trans_le (le_max_right _ _)⟩
    obtain ⟨k, hk, hz'⟩ := hs
    rw [← hz', ← hk, ink, P.stripe_stop D.hp, P.stripe_stop D.hq, add_zero]

theorem same_stop (he : dest i = dest j) : D.finish i = D.finish j := by
  rcases le_total (ord (P.out (dest i) i)) (ord (P.out (dest j) j)) with h | h
  · exact D.stop_le he h
  · exact (D.stop_le he.symm h).symm

private theorem propagate (hp : p ≠ j) (hq : q ≠ j) (h : P.Segment j s u)
    (avoid : P.rank v ≤ P.rank u → P.vis v j →
      ¬P.gap v p q (P.inn v j) ∧ ¬P.gap v p q (P.out v j)) :
    D.start j = D.color (P.out u j) := by
  induction h with
  | refl => rfl
  | @tail a b _ e ih =>
    obtain ⟨hr, hb, hs, _⟩ := P.step_data e
    have hin : b = v → ¬P.gap v p q (P.inn b j) := by
      rintro rfl
      exact (avoid le_rfl hb).1
    have hout : ¬(b = v ∧ P.gap v p q (P.out b j)) := by
      rintro ⟨rfl, h⟩
      exact (avoid le_rfl hb).2 h
    rw [ih (fun h => avoid (h.trans hr.le)), D.travel hp hq e,
      D.through hp hq hb hs hin, bit_false hout, add_zero]

theorem unchanged (hp : p ≠ j) (hq : q ≠ j)
    (avoid : P.vis v j → ¬P.gap v p q (P.inn v j) ∧ ¬P.gap v p q (P.out v j)) :
    D.start j = D.finish j :=
  D.propagate hp hq (P.from_source (P.dst j)) (fun _ => avoid)

theorem changed (hp : p ≠ j) (hq : q ≠ j) (e : P.Step j v w)
    (hin : ¬P.gap v p q (P.inn v j)) (hout : P.gap v p q (P.out v j)) :
    D.start j = D.b w + 1 := by
  obtain ⟨u, prev⟩ := P.step_prev e.1 D.hs
  have he := (P.step_data e).1
  have hz : P.rank v < P.rank (loc (P.inn w j)) := by
    rw [← (P.step_data e).2.2.2, e.2.2]
    exact he
  rw [D.propagate hp hq (P.from_source prev.1)
        (fun h => (not_le.mpr (P.step_data prev).1 h).elim),
      D.travel hp hq prev, D.through hp hq e.1 D.hs (fun _ => hin),
      bit_true (And.intro rfl hout), D.travel hp hq e, D.late hz, ← (P.step_data e).2.2.2,
      e.2.2]

end Paths.Trace
end Msverify.Planar.Color
