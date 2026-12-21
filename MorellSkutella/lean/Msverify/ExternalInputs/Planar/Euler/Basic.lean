/-
A finite rotation system. Vertex names may range over an infinite type.
The Euler count omits isolated vertices, uses the faces of each component
separately and allows loops and parallel edges.
-/
import Msverify.ExternalInputs.Planar.Color.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace Msverify.Planar.Euler

variable {S V : Type*}

/-- Only vertices incident to a dart are counted. -/
abbrev Vertices (loc : S → V) := Set.range loc

/-- The orbits of dart reversal. -/
abbrev Edges (mate : S → S) := Quot (fun x y => mate x = y)

/-- Corners are indexed by the dart immediately *after* them in the rotation. -/
abbrev Faces (rot : Equiv.Perm S) (mate : S → S) :=
  Quot (fun x y => rot (mate x) = y)

/-- Move within a vertex or across an edge, taking equivalence closure. -/
abbrev Components (loc : S → V) (mate : S → S) :=
  Quot (fun x y => loc x = loc y ∨ mate x = y)

/-- Successor in the local order, wrapping from the last to the first dart. -/
structure Rotation (loc : S → V) (ord : S → ℕ) (rot : Equiv.Perm S) : Prop where
  same : ∀ z, loc (rot z) = loc z
  step : ∀ z,
    (ord z < ord (rot z) ∧
      ∀ y, loc y = loc z → ord y < ord (rot z) → ord y ≤ ord z) ∨
    (∀ y, loc y = loc z → ord y ≤ ord z ∧ ord (rot z) ≤ ord y)

/-- Combinatorial Euler criterion. There are no stop slots at this stage. -/
structure GenusZero [Fintype S] (loc : S → V) (ord : S → ℕ) (mate : S → S) : Prop where
  distinct : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y
  invol : Function.Involutive mate
  free : ∀ z, mate z ≠ z
  euler : ∃ rot : Equiv.Perm S, Rotation loc ord rot ∧
    Nat.card (Vertices loc) + Nat.card (Faces rot mate) =
      Nat.card (Edges mate) + 2 * Nat.card (Components loc mate)

variable {loc : S → V} {ord : S → ℕ} {rot : Equiv.Perm S}

/-- Invariance on just the non-wrapping steps already gives constancy
on a vertex. Walk backwards to the lower of the two requested darts. -/
theorem Rotation.constant {X : Type*} (h : Rotation loc ord rot)
    (hd : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y)
    (u : S → X) (hu : ∀ z, ord z < ord (rot z) → u (rot z) = u z)
    {x y : S} (hl : loc x = loc y) : u x = u y := by
  have aux (a b : S) (hab : loc a = loc b) (hle : ord a ≤ ord b) : u a = u b := by
    induction b using (measure ord).wf.induction with
    | h b ih =>
      rcases hle.eq_or_lt with heq | hlt
      · rw [hd hab heq]
      let w := rot.symm b
      have hw : rot w = b := rot.apply_symm_apply b
      have hwb : loc b = loc w := hw ▸ h.same w
      have haw := hab.trans hwb
      have step := h.step w
      rw [hw] at step
      rcases step with ⟨hwlt, himm⟩ | wrap
      · have hstep := hu w (hw.symm ▸ hwlt)
        rw [hw] at hstep
        exact (ih w hwlt haw (himm a haw hlt)).trans hstep.symm
      · exact absurd (wrap a haw).2 (not_le.mpr hlt)
  rcases le_total (ord x) (ord y) with le | le
  · exact aux x y hl le
  · exact (aux y x hl.symm le).symm

end Msverify.Planar.Euler
