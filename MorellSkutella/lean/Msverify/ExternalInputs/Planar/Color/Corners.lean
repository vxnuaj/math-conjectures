/-
Evaluating sums of prefix marks on rotations. Endpoint corrections
allow the two chosen paths to end at the middle of a block.
-/
import Msverify.ExternalInputs.Planar.Color.Trail

namespace Msverify.Planar.Color

open Finset

variable {V S J : Type*} [LinearOrder J]
    {loc : S → V} {ord : S → ℕ} {mate : S → S}
    {s : V} {dest : J → V} (P : Paths loc ord mate s dest)

open Classical

/-- A parity bit. -/
noncomputable def bit (p : Prop) : ZMod 2 := if p then 1 else 0

@[simp] theorem bit_true {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := if_neg h

theorem bit_between {a b x : ℕ} (ha : a ≠ x) (hb : b ≠ x) :
    bit (a < x) + bit (b < x) = bit (Between a b x) := by
  by_cases h : a < x <;> by_cases h' : b < x
  · rw [bit_true h, bit_true h', two, bit_false (by unfold Between; omega)]
  · rw [bit_true h, bit_false h', add_zero, bit_true (by unfold Between; omega)]
  · rw [bit_false h, bit_true h', zero_add, bit_true (by unfold Between; omega)]
  · rw [bit_false h, bit_false h', zero_add, bit_false (by unfold Between; omega)]

namespace Paths

variable {u v : V} {i j : J}

private theorem off_sum {B : Finset S} (hb : ∀ z ∈ B, loc z = u)
    (h : ¬(P.vis u i ∧ P.Segment i u v)) :
    ∑ z ∈ B, P.stripe v i z = 0 := by
  apply sum_eq_zero
  intro z hz
  unfold stripe
  refine if_neg (fun ⟨ht, he, _⟩ => h ?_)
  have a := (P.cover z).1
  rw [ht, hb z hz] at a
  rw [hb z hz] at he
  exact ⟨a, he⟩

private theorem on_sum (hi : P.vis v i) {B : Finset S} (hb : ∀ z ∈ B, loc z = u)
    (hu : P.vis u i) (hs : P.Segment i u v) :
    ∑ z ∈ B, P.stripe v i z =
      bit (u ≠ v ∧ P.out u i ∈ B) + bit (u ≠ s ∧ P.inn u i ∈ B) := by
  calc
    _ = ∑ z ∈ B, ((if z = P.out u i then bit (u ≠ v) else 0) +
          if z = P.inn u i then bit (u ≠ s) else 0) := by
      refine sum_congr rfl ?_
      intro z hz
      by_cases he : z = P.out u i
      · rw [he, P.stripe_out hi hu]
        by_cases hu' : u = s
        · subst u; simp [hs, bit]
        · simp [hs, P.out_ne_in hu hu hu', bit]
      rw [if_neg he, zero_add]
      by_cases h : u ≠ s ∧ z = P.inn u i
      · rw [h.2, P.stripe_in hi hu h.1]
        simp [hs, h.1]
      have hn : P.tag z ≠ i := by
        intro hzi
        have hc := (P.cover z).2
        rw [hb z hz, hzi] at hc
        exact h (hc.resolve_left he)
      rw [stripe, if_neg (by exact fun e => hn e.1)]
      split
      · exact (bit_false (fun a => h ⟨a, by assumption⟩)).symm
      · rfl
    _ = _ := by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      by_cases hout : P.out u i ∈ B <;> by_cases hin : P.inn u i ∈ B <;>
        simp [hout, hin]

variable [Fintype S] [DecidableEq V]

theorem stripe_parity (hi : P.vis v i) (u : V) :
    ∑ z with loc z = u, P.stripe v i z = bit (u = s) + bit (u = v) := by
  have hb : ∀ z ∈ univ.filter (fun z => loc z = u), loc z = u :=
    fun _ hz => (mem_filter.mp hz).2
  by_cases h : P.vis u i ∧ P.Segment i u v
  · rw [P.on_sum hi hb h.1 h.2]
    simp only [mem_filter, mem_univ, true_and, P.outLoc h.1, and_true]
    by_cases he : u = s
    · subst u; by_cases hv : s = v <;> simp [hv, two]
    · simp only [P.inLoc h.1 he, and_true]
      simp only [bit_true he, bit_false he, zero_add]
      by_cases hv : u = v <;> simp [hv, two]
  · have h₁ : u ≠ s := by
      rintro rfl
      exact h ⟨P.src i, P.from_source hi⟩
    have h₂ : u ≠ v := by
      rintro rfl
      exact h ⟨hi, .refl⟩
    rw [P.off_sum hb h, bit_false h₁, bit_false h₂, zero_add]

/-- Contribution of a single prefix to a slot's preceding corner. -/
noncomputable def partialSum (v : V) (i : J) (z : S) : ZMod 2 :=
  ∑ y with loc y = loc z ∧ ord y < ord z, P.stripe v i y

private theorem partial_off {z : S} (hz : loc z = u)
    (h : ¬(P.vis u i ∧ P.Segment i u v)) : P.partialSum v i z = 0 := by
  apply P.off_sum _ h
  exact fun y hy => (mem_filter.mp hy).2.1.trans hz

private theorem partial_on (hi : P.vis v i) {z : S} (hz : loc z = u)
    (hu : P.vis u i) (hs : P.Segment i u v) :
    P.partialSum v i z =
      bit (u ≠ v ∧ ord (P.out u i) < ord z) + bit (u ≠ s ∧ ord (P.inn u i) < ord z) := by
  unfold partialSum
  rw [P.on_sum hi (fun y hy => (mem_filter.mp hy).2.1.trans hz) hu hs]
  by_cases he : u = s
  · simp only [mem_filter, mem_univ, true_and, hz, P.outLoc hu]
    simp [he]
  · simp [hz, P.outLoc hu, P.inLoc hu he, he]

theorem source_sum (hi : P.vis v i) (h : v ≠ s) (j : J) :
    P.partialSum v i (P.out s j) = bit (i < j) := by
  rw [P.partial_on hi (P.outLoc (P.src j)) (P.src i) (P.from_source hi)]
  have hm : ord (P.out s i) < ord (P.out s j) ↔ i < j := P.mono.lt_iff_lt
  simp [Ne.symm h, hm]

private theorem corrected_sum (hi : P.vis v i) (hu : P.vis u i) (hs : u ≠ s)
    (he : P.Segment i u v) {z : S} (hz : loc z = u) (ht : P.tag z ≠ i) :
    P.partialSum v i z + bit (u = v ∧ ord (P.out u i) < ord z) =
      bit (Between (ord (P.inn u i)) (ord (P.out u i)) (ord z)) := by
  have ha : ord (P.inn u i) ≠ ord z := fun h =>
    ht ((congrArg P.tag (P.distinct ((P.inLoc hu hs).trans hz.symm) h)).symm.trans
      (P.inTag hu hs))
  have hb : ord (P.out u i) ≠ ord z := fun h =>
    ht ((congrArg P.tag (P.distinct ((P.outLoc hu).trans hz.symm) h)).symm.trans
      (P.outTag hu))
  rw [P.partial_on hi hz hu he, ← bit_between ha hb]
  simp only [hs, ne_eq, not_false_eq_true, true_and]
  by_cases huv : u = v <;> simp [huv, add_comm]

theorem partial_noncross (hi : P.vis v i) (hj : P.vis u j) (hs : u ≠ s) (hne : i ≠ j) :
    P.partialSum v i (P.inn u j) + bit (u = v ∧ ord (P.out u i) < ord (P.inn u j)) =
    P.partialSum v i (P.out u j) + bit (u = v ∧ ord (P.out u i) < ord (P.out u j)) := by
  by_cases h : P.vis u i ∧ P.Segment i u v
  · rw [P.corrected_sum hi h.1 hs h.2 (P.inLoc hj hs) (by rw [P.inTag hj hs]; exact hne.symm),
        P.corrected_sum hi h.1 hs h.2 (P.outLoc hj) (by rw [P.outTag hj]; exact hne.symm),
        P.noncross hs h.1 hj hne]
  · have he : u ≠ v := by rintro rfl; exact h ⟨hi, .refl⟩
    rw [P.partial_off (P.inLoc hj hs) h, P.partial_off (P.outLoc hj) h]
    simp [he]

end Paths
end Msverify.Planar.Color
