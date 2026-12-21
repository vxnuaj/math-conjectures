/-
From the Euler count on dart orbits to the local parity interface.
-/
import Msverify.ExternalInputs.Planar.Euler.Chains

namespace Msverify.Planar.Euler

open Finset LinearMap

local notation "K" => ZMod 2

variable {S V : Type*} [Fintype S] [DecidableEq V]
  {loc : S → V} {ord : S → ℕ} {rot : Equiv.Perm S} {mate : S → S}

/-- Vanishing at each vertex gives vanishing against every vertex coloring. -/
theorem cycle_of_even (d : Edges mate → K)
    (he : ∀ v, ∑ z with loc z = v, d (edge mate z) = 0) :
    d ∈ (range (incidence loc mate)).dualCoannihilator := by
  refine (Submodule.mem_dualCoannihilator _).mpr ?_
  rintro _ ⟨u, rfl⟩
  rw [incidence_apply, ← sum_fiberwise_of_maps_to
    (fun _ => mem_image_of_mem loc : ∀ z ∈ (univ : Finset S), loc z ∈ univ.image loc)]
  apply sum_eq_zero
  intro v hv
  obtain ⟨a, _, ha⟩ := mem_image.mp hv
  have hu (z) (hz : z ∈ univ.filter (fun z => loc z = v)) :
      vertex loc z = vertex loc a := Subtype.ext ((mem_filter.mp hz).2.trans ha.symm)
  calc
    _ = ∑ z with loc z = v, u (vertex loc a) * d (edge mate z) :=
      sum_congr rfl (fun z hz => by rw [hu z hz])
    _ = 0 := by rw [← mul_sum, he v, mul_zero]

/-- Increasing to the next position adds exactly one more term to the prefix. -/
theorem before_step (hr : Rotation loc ord rot)
    (hd : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y)
    (c : S → K) (z : S) (hz : ord z < ord (rot z)) :
    Color.before loc ord 0 c (rot z) = Color.before loc ord 0 c z + c z := by
  classical
  rcases hr.step z with ⟨_, hs⟩ | hw
  · let A := univ.filter (fun y => loc y = loc z ∧ ord y < ord z)
    have hzA : z ∉ A := by simp [A]
    have he : univ.filter (fun y => loc y = loc z ∧ ord y < ord (rot z)) = insert z A := by
      ext y
      simp only [A, mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨hl, hlt⟩
        rcases (hs y hl hlt).eq_or_lt with heq | hlt'
        · exact Or.inl (hd hl heq)
        · exact Or.inr ⟨hl, hlt'⟩
      · rintro (rfl | ⟨hl, hlt⟩)
        · exact ⟨rfl, hz⟩
        · exact ⟨hl, hlt.trans hz⟩
    simp only [Color.before, hr.same z, Pi.zero_apply, zero_add]
    rw [he, sum_insert hzA, add_comm]
  · exact absurd (hw z rfl).2 (not_le.mpr hz)

/-- Integrate face colors into one starting color per vertex. -/
theorem exists_base (hr : Rotation loc ord rot)
    (hd : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y)
    (c x : S → K) (hx : ∀ z, x (rot z) = x z + c z) :
    ∃ b : V → K, ∀ z, Color.before loc ord b c z = x z := by
  classical
  let u := fun z => x z - Color.before loc ord 0 c z
  have hu (z : S) (hz : ord z < ord (rot z)) : u (rot z) = u z := by
    simp only [u, hx z, before_step hr hd c z hz, add_sub_add_right_eq_sub]
  let b := fun v => if h : ∃ z, loc z = v then u h.choose else 0
  refine ⟨b, fun z => ?_⟩
  have hb : b (loc z) = u z := by
    have h : ∃ y, loc y = loc z := ⟨z, rfl⟩
    dsimp only [b]
    rw [dif_pos h]
    exact hr.constant hd u hu h.choose_spec
  unfold Color.before
  rw [hb]
  simp only [u, Color.before, Pi.zero_apply, zero_add, sub_add_cancel]

/-- The Euler condition on the original (paired) darts suffices for parity
separation. This assertion is independent of all path and flow data. -/
theorem GenusZero.plane (h : GenusZero loc ord mate) : Color.Plane loc ord mate := by
  intro c hc _ he
  obtain ⟨rot, hr, hcount⟩ := h.euler
  let d : Edges mate → K := Quot.lift c (by
    intro a b hab
    subst b
    exact (hc a).symm)
  have hd := cycle_of_even (loc := loc) (mate := mate) d he
  rw [← boundary_eq_cycles h.distinct hr h.invol h.free hcount] at hd
  obtain ⟨x, hx⟩ := hd
  let u := fun z => x (face rot mate z)
  have hu (z : S) : u (rot z) = u z + c z := by
    have hsum := congrFun hx (edge mate z)
    rw [boundary_apply] at hsum
    change u z + u (rot z) = c z at hsum
    rw [← hsum, ← add_assoc, twice, zero_add]
  obtain ⟨b, hb⟩ := exists_base hr h.distinct c u hu
  refine ⟨b, fun z => ?_⟩
  have hm : u (rot z) = u (mate z) := congrArg x (face_step rot h.invol z)
  rw [hb, hb, ← hm, hu, add_assoc, twice, add_zero]

end Msverify.Planar.Euler
