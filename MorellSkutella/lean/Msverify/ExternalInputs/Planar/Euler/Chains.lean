/-
Incidence and face boundaries of a rotation system over the binary field.
-/
import Msverify.ExternalInputs.Planar.Euler.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Msverify.Planar.Euler

open Finset Module LinearMap

variable {S V : Type*}

local notation "K" => ZMod 2

abbrev vertex (loc : S → V) : S → Vertices loc := Set.rangeFactorization loc
abbrev edge (mate : S → S) : S → Edges mate := Quot.mk _
abbrev face (rot : Equiv.Perm S) (mate : S → S) : S → Faces rot mate := Quot.mk _

theorem twice (x : K) : x + x = 0 :=
  add_eq_zero_iff_eq_neg.mpr (ZMod.neg_eq_self_mod_two x).symm

/-- A vector determined by its dart values and constant on components
can be recorded by just one field element per component. -/
theorem component_bound [Fintype S] {T : Type*} {loc : S → V} {mate : S → S}
    (W : Submodule K (T → K)) (read : S → T) (hs : Function.Surjective read)
    (hl : ∀ x ∈ W, ∀ a b, loc a = loc b → x (read a) = x (read b))
    (hm : ∀ x ∈ W, ∀ a, x (read (mate a)) = x (read a)) :
    finrank K W ≤ Nat.card (Components loc mate) := by
  let p : W →ₗ[K] (Components loc mate → K) := {
    toFun := fun x => Quot.lift (fun a => x.1 (read a)) (by
      intro a b h
      rcases h with h | h
      · exact hl x.1 x.2 a b h
      · subst b
        exact (hm x.1 x.2 a).symm)
    map_add' := by
      intro x y
      funext q
      induction q using Quot.inductionOn
      rfl
    map_smul' := by
      intro c x
      funext q
      induction q using Quot.inductionOn
      rfl }
  have hi : Function.Injective p := by
    intro x y h
    apply Subtype.ext
    funext t
    obtain ⟨a, rfl⟩ := hs t
    exact congrFun h (Quot.mk _ a)
  letI := Fintype.ofFinite (Components loc mate)
  rw [Nat.card_eq_fintype_card, ← finrank_pi K]
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- The two sides of an edge carry the same sum of adjacent face values. -/
def boundary (rot : Equiv.Perm S) {mate : S → S} (hm : Function.Involutive mate) :
    (Faces rot mate → K) →ₗ[K] (Edges mate → K) where
  toFun x := Quot.lift (fun z => x (face rot mate z) + x (face rot mate (mate z))) (by
    intro z y hy
    subst y
    rw [hm z, add_comm])
  map_add' x y := by
    funext q
    induction q using Quot.inductionOn
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    funext q
    induction q using Quot.inductionOn
    exact (mul_add _ _ _).symm

variable {loc : S → V} {ord : S → ℕ} {rot : Equiv.Perm S} {mate : S → S}

theorem face_step (rot : Equiv.Perm S) (hm : Function.Involutive mate) (z : S) :
    face rot mate (rot z) = face rot mate (mate z) :=
  by
    symm
    apply Quot.sound
    exact congrArg rot (hm z)

theorem boundary_apply (rot : Equiv.Perm S) (hm : Function.Involutive mate)
    (x : Faces rot mate → K) (z : S) :
    boundary rot hm x (edge mate z) = x (face rot mate z) + x (face rot mate (rot z)) := by
  rw [face_step rot hm z]
  rfl

theorem ker_boundary_bound [Fintype S]
    (hd : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y)
    (hr : Rotation loc ord rot) (hm : Function.Involutive mate) :
    finrank K (ker (boundary rot hm)) ≤ Nat.card (Components loc mate) := by
  have he (x : Faces rot mate → K) (hx : x ∈ ker (boundary rot hm)) (z : S) :
      x (face rot mate (mate z)) = x (face rot mate z) := by
    have h := congrFun (mem_ker.mp hx) (edge mate z)
    change x (face rot mate z) + x (face rot mate (mate z)) = 0 at h
    rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at h
    exact h.symm
  apply component_bound _ (face rot mate) Quot.mk_surjective _ he
  intro x hx a b hab
  apply hr.constant hd (fun z => x (face rot mate z)) _ hab
  intro z _
  rw [face_step rot hm, he x hx]

/-- Pair a vertex coloring with edge labels by summing over darts. -/
def incidence [Fintype S] (loc : S → V) (mate : S → S) :
    (Vertices loc → K) →ₗ[K] Module.Dual K (Edges mate → K) where
  toFun u := {
    toFun := fun c => ∑ z : S, u (vertex loc z) * c (edge mate z)
    map_add' := by
      intro c d
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
    map_smul' := by
      intro k c
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
      exact sum_congr rfl (fun z _ => mul_left_comm _ _ _) }
  map_add' u v := by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, sum_add_distrib, LinearMap.add_apply]
  map_smul' k u := by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply,
      mul_sum, mul_assoc]

theorem incidence_apply [Fintype S] (u : Vertices loc → K) (c : Edges mate → K) :
    incidence loc mate u c = ∑ z : S, u (vertex loc z) * c (edge mate z) := rfl

/-- A test supported on the edge of z counts its two darts, even for a loop. -/
theorem incidence_single [Fintype S] (hm : Function.Involutive mate)
    (hf : ∀ z, mate z ≠ z) (u : Vertices loc → K) (z : S) :
    ∃ c : Edges mate → K, incidence loc mate u c =
      u (vertex loc z) + u (vertex loc (mate z)) := by
  classical
  let c : Edges mate → K := Quot.lift (fun a => if a = z ∨ a = mate z then 1 else 0) (by
    intro a b hab
    subst b
    have he : (a = z ∨ a = mate z) ↔ (mate a = z ∨ mate a = mate z) := by
      rw [hm.injective.eq_iff]
      have hma : mate a = z ↔ a = mate z :=
        ⟨fun h => (hm a).symm.trans (congrArg mate h), fun h => h ▸ hm z⟩
      rw [hma, or_comm]
    simp only [he])
  refine ⟨c, ?_⟩
  rw [incidence_apply]
  change (∑ a : S, u (vertex loc a) * (if a = z ∨ a = mate z then 1 else 0)) = _
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  have he : (univ.filter (fun a => a = z ∨ a = mate z)) = {z, mate z} := by
    ext a
    simp
  rw [he, sum_pair (Ne.symm (hf z))]

theorem ker_incidence_bound [Fintype S] (loc : S → V)
    (hm : Function.Involutive mate) (hf : ∀ z, mate z ≠ z) :
    finrank K (ker (incidence loc mate)) ≤ Nat.card (Components loc mate) := by
  apply component_bound _ (vertex loc) Set.rangeFactorization_surjective
  · intro u _ a b hab
    exact congrArg u (Subtype.ext hab)
  · intro u hu a
    obtain ⟨c, hc⟩ := incidence_single hm hf u a
    rw [mem_ker.mp hu, LinearMap.zero_apply, eq_comm, add_eq_zero_iff_eq_neg,
      ZMod.neg_eq_self_mod_two] at hc
    exact hc.symm

/-- The face boundary of a coloring annihilates every incidence test.
The sum over the next corners is a permutation of the first sum. -/
theorem boundary_le_cycles [Fintype S] (hr : Rotation loc ord rot)
    (hm : Function.Involutive mate) :
    range (boundary rot hm) ≤ (range (incidence loc mate)).dualCoannihilator := by
  rintro _ ⟨x, rfl⟩
  refine (Submodule.mem_dualCoannihilator _).mpr ?_
  rintro _ ⟨u, rfl⟩
  rw [incidence_apply]
  simp only [boundary_apply, mul_add, sum_add_distrib]
  let f := fun z => u (vertex loc z) * x (face rot mate z)
  have he : (∑ z, u (vertex loc z) * x (face rot mate (rot z))) = ∑ z, f z := by
    rw [← Equiv.sum_comp rot f]
    refine sum_congr rfl ?_
    intro z _
    have hv : vertex loc (rot z) = vertex loc z := Subtype.ext (hr.same z)
    simp only [f, hv]
  rw [he]
  exact twice _

theorem finrank_labels (T : Type*) [Finite T] : finrank K (T → K) = Nat.card T := by
  letI := Fintype.ofFinite T
  rw [finrank_pi, Nat.card_eq_fintype_card]

/-- Euler's equality forces every cycle to be a face boundary. -/
theorem boundary_eq_cycles [Fintype S]
    (hd : ∀ ⦃x y⦄, loc x = loc y → ord x = ord y → x = y)
    (hr : Rotation loc ord rot) (hm : Function.Involutive mate)
    (hf : ∀ z, mate z ≠ z)
    (he : Nat.card (Vertices loc) + Nat.card (Faces rot mate) =
      Nat.card (Edges mate) + 2 * Nat.card (Components loc mate)) :
    range (boundary rot hm) = (range (incidence loc mate)).dualCoannihilator := by
  apply Submodule.eq_of_le_of_finrank_le (boundary_le_cycles hr hm)
  have h₁ := ker_incidence_bound loc hm hf
  have h₂ := ker_boundary_bound hd hr hm
  have h₃ := finrank_range_add_finrank_ker (incidence loc mate)
  have h₄ := finrank_range_add_finrank_ker (boundary rot hm)
  have h₅ := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (incidence loc mate))
  rw [finrank_labels] at h₃ h₄ h₅
  omega

end Msverify.Planar.Euler
