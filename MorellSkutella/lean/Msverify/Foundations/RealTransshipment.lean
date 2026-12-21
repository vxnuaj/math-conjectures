/-
Real transshipment with finite signed bounds. See RealTransshipment.md.
Minimization of a squared imbalance supplies a cut on failure.
-/
import Msverify.Shared.DirectedCuts

namespace Msverify.RealTransshipment

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
variable (tail head : A → V)

/-- Desired minus achieved divergence, signed at each vertex. -/
noncomputable def residual (b : V → ℝ) (f : A → ℝ) (v : V) :=
  b v - div tail head f v

/-- A continuous objective on the closed, bounded box of arc loads. -/
noncomputable def error (b : V → ℝ) (f : A → ℝ) : ℝ :=
  ∑ v, (residual tail head b f v)^2

theorem exists_min {l u : A → ℝ} (hlu : ∀ a, l a ≤ u a) (b : V → ℝ) :
    ∃ f ∈ Set.Icc l u, IsMinOn (error tail head b) (Set.Icc l u) f := by
  have hc : Continuous (error tail head b) := by
    unfold error residual div
    fun_prop
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hlu) hc.continuousOn

variable {l u f : A → ℝ} {b : V → ℝ}

/-- Add `d` to one selected arc. The perturbation may have either sign. -/
noncomputable def edit (f : A → ℝ) (a : A) (d : ℝ) (e : A) : ℝ := by
  classical
  exact f e + if a = e then d else 0

omit [Fintype A] in
theorem edit_mem (hf : f ∈ Set.Icc l u) (a : A) {d : ℝ}
    (hl : l a ≤ f a + d) (hu : f a + d ≤ u a) :
    edit f a d ∈ Set.Icc l u := by
  constructor
  · intro e
    by_cases h : a = e
    · subst e
      simpa [edit] using hl
    · simpa [edit, h] using hf.1 e
  · intro e
    by_cases h : a = e
    · subst e
      simpa [edit] using hu
    · simpa [edit, h] using hf.2 e

omit [Fintype V] in
theorem residual_edit (b : V → ℝ) (f : A → ℝ) (a : A) (d : ℝ) (v : V) :
    residual tail head b (edit f a d) v = residual tail head b f v -
      (if tail a = v then d else 0) + (if head a = v then d else 0) := by
  classical
  simp [residual, div, edit, Finset.sum_add_distrib]
  ring

/-- A change on a nonloop arc changes only its two endpoint squares. -/
theorem error_edit (b : V → ℝ) (f : A → ℝ) (a : A) (hne : tail a ≠ head a) (d : ℝ) :
    error tail head b (edit f a d) - error tail head b f =
      2 * (d * (d - residual tail head b f (tail a) + residual tail head b f (head a))) := by
  let r := residual tail head b f
  have hv (v : V) :
      (residual tail head b (edit f a d) v)^2 - (r v)^2 =
        (if tail a = v then d^2 - 2*d*r (tail a) else 0) +
        (if head a = v then d^2 + 2*d*r (head a) else 0) := by
    rw [residual_edit]
    by_cases ht : tail a = v
    · subst v
      simp [r, Ne.symm hne]
      ring
    by_cases hh : head a = v
    · subst v
      simp [r, hne]
      ring
    simp [ht, hh, r]
  unfold error
  rw [← Finset.sum_sub_distrib]
  change (∑ v, ((residual tail head b (edit f a d) v)^2 - (r v)^2)) = _
  simp_rw [hv]
  rw [Finset.sum_add_distrib]
  simp [r]
  ring


theorem optimality (hf : f ∈ Set.Icc l u)
    (hmin : IsMinOn (error tail head b) (Set.Icc l u) f)
    (a : A) (hne : tail a ≠ head a) {d : ℝ}
    (hl : l a ≤ f a + d) (hu : f a + d ≤ u a) :
    0 ≤ d * (d - residual tail head b f (tail a) + residual tail head b f (head a)) := by
  have h : error tail head b f ≤ error tail head b (edit f a d) :=
    hmin (edit_mem hf a hl hu)
  linarith [error_edit tail head b f a hne d]

/-- A positive residual gap leaves no upward slack. -/
theorem at_upper (hf : f ∈ Set.Icc l u)
    (hmin : IsMinOn (error tail head b) (Set.Icc l u) f) (a : A)
    (hgap : residual tail head b f (head a) < residual tail head b f (tail a)) :
    f a = u a := by
  have hne : tail a ≠ head a := by intro h; rw [h] at hgap; exact lt_irrefl _ hgap
  refine le_antisymm (hf.2 a) ?_
  by_contra! hslack
  let r := residual tail head b f
  let d := min (u a - f a) ((r (tail a) - r (head a)) / 2)
  have hd : 0 < d := lt_min (by linarith) (half_pos (sub_pos.mpr hgap))
  have hlt : d - r (tail a) + r (head a) < 0 := by
    have hle : d ≤ (r (tail a) - r (head a)) / 2 := min_le_right _ _
    linarith
  have hlo : l a ≤ f a + d := (hf.1 a).trans (le_add_of_nonneg_right hd.le)
  have hup : f a + d ≤ u a := by
    have hle : d ≤ u a - f a := min_le_left _ _
    linarith
  exact (mul_neg_of_pos_of_neg hd hlt).not_ge
    (optimality tail head hf hmin a hne hlo hup)

/-- A negative residual gap leaves no downward slack. -/
theorem at_lower (hf : f ∈ Set.Icc l u)
    (hmin : IsMinOn (error tail head b) (Set.Icc l u) f) (a : A)
    (hgap : residual tail head b f (tail a) < residual tail head b f (head a)) :
    f a = l a := by
  have hne : tail a ≠ head a := by intro h; rw [h] at hgap; exact lt_irrefl _ hgap
  refine le_antisymm ?_ (hf.1 a)
  by_contra! hslack
  let r := residual tail head b f
  let d := min (f a - l a) ((r (head a) - r (tail a)) / 2)
  have hd : 0 < d := lt_min (by linarith) (half_pos (sub_pos.mpr hgap))
  have hgt : 0 < -d - r (tail a) + r (head a) := by
    have hle : d ≤ (r (head a) - r (tail a)) / 2 := min_le_right _ _
    linarith
  have hlo : l a ≤ f a + -d := by
    have hle : d ≤ f a - l a := min_le_left _ _
    linarith
  have hup : f a + -d ≤ u a := (add_le_of_nonpos_right (neg_nonpos.mpr hd.le)).trans (hf.2 a)
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hgt).not_ge
    (optimality tail head hf hmin a hne hlo hup)

/-- The net capacity of a cut, with lower bounds counted on entries. -/
noncomputable def bound (l u : A → ℝ) (S : Finset V) : ℝ :=
  (∑ a ∈ outCut tail head S, u a) - ∑ a ∈ inCut tail head S, l a

/-- At a minimum, the divergence across the positive-residual cut
equals its net capacity. -/
theorem positive_cut (hf : f ∈ Set.Icc l u)
    (hmin : IsMinOn (error tail head b) (Set.Icc l u) f) :
    let S := Finset.univ.filter fun v => 0 < residual tail head b f v
    (∑ v ∈ S, div tail head f v) = bound tail head l u S := by
  intro S
  have hp (v : V) : v ∈ S ↔ 0 < residual tail head b f v := by simp [S]
  rw [crossing_identity, bound]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ht, hh⟩ := (Finset.mem_filter.mp ha).2
    exact at_upper tail head hf hmin a
      (lt_of_le_of_lt (le_of_not_gt (mt (hp _).mpr hh)) ((hp _).mp ht))
  · apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ht, hh⟩ := (Finset.mem_filter.mp ha).2
    exact at_lower tail head hf hmin a
      (lt_of_le_of_lt (le_of_not_gt (mt (hp _).mpr ht)) ((hp _).mp hh))


theorem sum_div_zero (f : A → ℝ) : ∑ v, div tail head f v = 0 := by
  rw [crossing_identity]
  simp [inCut, outCut]

/-- Sufficiency for arbitrary real balances and finite, possibly signed,
real bounds. No acyclicity, connectedness or rationality is required. -/
theorem of_cut (hlu : ∀ a, l a ≤ u a) (hb : ∑ v, b v = 0)
    (hcut : ∀ S : Finset V, ∑ v ∈ S, b v ≤ bound tail head l u S) :
    ∃ f : A → ℝ, (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧ ∀ v, div tail head f v = b v := by
  obtain ⟨f, hf, hmin⟩ := exists_min tail head hlu b
  refine ⟨f, fun a => ⟨hf.1 a, hf.2 a⟩, ?_⟩
  let S := Finset.univ.filter fun v => 0 < residual tail head b f v
  have hle (v : V) : b v ≤ div tail head f v := by
    by_contra! hgt
    have hmem : v ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr hgt⟩
    have hlt : (∑ v ∈ S, div tail head f v) < ∑ v ∈ S, b v := by
      apply Finset.sum_lt_sum _ ⟨v, hmem, hgt⟩
      intro w hw
      exact (sub_pos.mp (Finset.mem_filter.mp hw).2).le
    exact hlt.not_ge ((hcut S).trans_eq (positive_cut tail head hf hmin).symm)
  intro v
  refine le_antisymm ?_ (hle v)
  by_contra! hgt
  have hlt : (∑ w, b w) < ∑ w, div tail head f w :=
    Finset.sum_lt_sum (fun w _ => hle w) ⟨v, Finset.mem_univ _, hgt⟩
  rw [hb, sum_div_zero] at hlt
  exact lt_irrefl _ hlt

/-- Exact criterion, with no hidden balance or endpoint compatibility
assumptions. The lower bound may be negative. -/
theorem iff_cut :
    (∃ f : A → ℝ, (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧ ∀ v, div tail head f v = b v) ↔
    (∀ a, l a ≤ u a) ∧ (∑ v, b v = 0) ∧
      (∀ S : Finset V, ∑ v ∈ S, b v ≤ bound tail head l u S) := by
  constructor
  · rintro ⟨f, hbound, hdiv⟩
    refine ⟨fun a => (hbound a).1.trans (hbound a).2, ?_, ?_⟩
    · simp_rw [← hdiv]
      exact sum_div_zero tail head f
    · intro S
      simp_rw [← hdiv]
      rw [crossing_identity, bound]
      exact sub_le_sub (Finset.sum_le_sum (fun a _ => (hbound a).2))
        (Finset.sum_le_sum fun a _ => (hbound a).1)
  · rintro ⟨hlu, hb, hcut⟩
    exact of_cut tail head hlu hb hcut

/-- A negative balance at an isolated vertex passes all upper cuts. -/
theorem balance_required :
    let e := fun _ : Empty => ()
    let z := fun _ : Empty => (0 : ℝ)
    (∀ S : Finset Unit, (∑ _v ∈ S, (-1 : ℝ)) ≤ bound e e z z S) ∧
    ¬ ∃ f : Empty → ℝ, ∀ v, div e e f v = -1 := by
  intro e z
  refine ⟨?_, ?_⟩
  · intro S
    simp [bound, outCut, inCut]
  · rintro ⟨f, hf⟩
    simpa [div] using hf ()

/-- Cuts cannot see a loop with inconsistent bounds. -/
theorem compatible_bounds_required :
    let e := fun _ : Unit => ()
    (∀ S : Finset Unit, (∑ _v ∈ S, (0 : ℝ)) ≤ bound e e (fun _ => 1) (fun _ => 0) S) ∧
    ¬ ∃ f : Unit → ℝ, ∀ a, 1 ≤ f a ∧ f a ≤ 0 := by
  intro e
  constructor
  · intro S
    by_cases h : () ∈ S <;> simp [bound, outCut, inCut, e, h]
  · rintro ⟨f, hf⟩
    exact one_pos.not_ge ((hf ()).1.trans (hf ()).2)

end Msverify.RealTransshipment
