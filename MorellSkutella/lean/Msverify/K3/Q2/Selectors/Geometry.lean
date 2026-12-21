/-
The primary doubled-mid count Φ, red overlap Ω and distance identities.
Distance is to the coordinate box, which does not impose conservation.
-/
import Msverify.K3.Q2.Selectors.Carriers

namespace Msverify.K3.Q2.Selectors

open FixedCarrier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  (X : K3FractionalFlow tail head I) (N : A → ℤ)

noncomputable def phi : ℤ := ∑ a, labelLower X N a

noncomputable def omegaScore : ℝ :=
  ∑ a, X.normalized 2 a * ((labelUpper N a : ℝ) + (labelLower X N a : ℝ))

noncomputable def redDistance : ℝ :=
  ∑ a, (X.normalized 2 a * (1 - (labelUpper N a : ℝ)) +
    (1 - X.normalized 2 a) * (labelLower X N a : ℝ))

noncomputable def aggregateDistance : ℝ :=
  ∑ a, |(N a : ℝ) - (X.normalized 0 a + X.normalized 1 a + X.normalized 2 a)|

noncomputable def clamp (a : A) : ℝ :=
  X.normalized 2 a * (labelUpper N a : ℝ) +
    (1 - X.normalized 2 a) * (labelLower X N a : ℝ)

def InRedBox (z : A → ℝ) : Prop :=
  ∀ a, (labelLower X N a : ℝ) ≤ z a ∧ z a ≤ (labelUpper N a : ℝ)

noncomputable def imbalance (S : Finset V) : Prop :=
  (∑ a ∈ outCut tail head S, (1 - X.normalized 2 a) * (labelUpper N a : ℝ)) +
    (∑ a ∈ inCut tail head S, X.normalized 2 a * (1 - (labelLower X N a : ℝ))) <
  (∑ a ∈ outCut tail head S, X.normalized 2 a * (1 - (labelUpper N a : ℝ))) +
    (∑ a ∈ inCut tail head S, (1 - X.normalized 2 a) * (labelLower X N a : ℝ))

def violates (S : Finset V) : Prop :=
  (∑ a ∈ outCut tail head S, labelUpper N a) - (∑ a ∈ inCut tail head S, labelLower X N a) <
    ∑ v ∈ S, endpointBalance I.source (I.terminal 2) 1 v

variable {X N}

omit [Fintype V] [DecidableEq A] in
theorem Cap.bounds (h : Cap X N) (a : A) :
    0 ≤ labelLower X N a ∧ labelLower X N a ≤ labelUpper N a ∧
    labelUpper N a ≤ 1 := by
  obtain ⟨C, rfl⟩ := h
  have hn := C.nonneg a
  unfold labelLower labelUpper
  split
  · next hm => have := C.mid_cap a hm; omega
  · omega

omit [Fintype V] [DecidableEq A] in
theorem Cap.doubled (h : Cap X N) (a : A) :
    labelLower X N a = 1 ↔ X.Mid a ∧ N a = 2 := by
  obtain ⟨C, rfl⟩ := h
  by_cases hm : X.Mid a
  · have := C.mid_cap a hm
    simp only [labelLower, hm, if_true, true_and]
    constructor <;> omega
  · simp [labelLower, hm]

omit [Fintype V] [DecidableEq A] in
theorem Cap.upper (h : Cap X N) (a : A) :
    labelUpper N a = 1 ↔ 0 < N a := by
  obtain ⟨C, rfl⟩ := h
  have := C.nonneg a
  unfold labelUpper
  omega

omit [Fintype V] [DecidableEq A] in
theorem Cap.phi_eq_card (h : Cap X N) [DecidablePred X.Mid] :
    phi X N = ((Finset.univ.filter fun a => X.Mid a ∧ N a = 2).card : ℤ) := by
  unfold phi
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro a _
  have := h.bounds a
  split
  · exact (h.doubled a).mpr (by assumption)
  · next ht =>
      have hn := mt (h.doubled a).mp ht
      omega

private theorem scalar_clamp {p : ℝ} {l u : ℤ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (hb : 0 ≤ l ∧ l ≤ u ∧ u ≤ 1) :
    let z := p * (u : ℝ) + (1-p) * (l : ℝ)
    let d := p * (1-(u : ℝ)) + (1-p) * (l : ℝ)
    ((l : ℝ) ≤ z ∧ z ≤ (u : ℝ)) ∧ |z-p| = d ∧
      ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ (u : ℝ) → d ≤ |x-p| := by
  have hcases : (l = 0 ∧ u = 0) ∨ (l = 0 ∧ u = 1) ∨ (l = 1 ∧ u = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Int.cast_zero, mul_zero, add_zero, sub_zero, mul_one, le_refl,
      zero_sub, abs_neg, abs_of_nonneg h0, true_and]
    intro x hx hx'
    rw [le_antisymm hx' hx, zero_sub, abs_neg, abs_of_nonneg h0]
  · simp [h0, h1, abs_nonneg]
  · simp only [Int.cast_one, mul_one, sub_self, mul_zero, zero_add, add_sub_cancel, le_refl,
      abs_of_nonneg (sub_nonneg.mpr h1), true_and]
    intro x hx hx'
    rw [le_antisymm hx' hx, abs_of_nonneg (sub_nonneg.mpr h1)]

/-- A minimum over the entire real coordinate box, without balance constraints. -/
theorem Cap.closest (h : Cap X N) :
    InRedBox X N (clamp X N) ∧
    (∑ a, |clamp X N a - X.normalized 2 a|) = redDistance X N ∧
    ∀ z, InRedBox X N z → redDistance X N ≤ ∑ a, |z a - X.normalized 2 a| := by
  have hc (a : A) := scalar_clamp (X.normalized_nonneg 2 a)
    (X.normalized_le_one (X.pathDecomposition tail head) 2 a) (h.bounds a)
  exact ⟨fun a => (hc a).1, Finset.sum_congr rfl (fun a _ => (hc a).2.1),
    fun z hz => Finset.sum_le_sum (fun a _ => (hc a).2.2 (z a) (hz a).1 (hz a).2)⟩

omit [Fintype V] [DecidableEq A] in
theorem distance_identity (X : K3FractionalFlow tail head I) (N : A → ℤ) :
    redDistance X N = (∑ a, X.normalized 2 a) + (phi X N : ℝ) - omegaScore X N := by
  unfold redDistance phi omegaScore
  rw [Int.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Fintype V] [DecidableEq A] in
theorem overlap_iff {N' : A → ℤ} (h : phi X N = phi X N') :
    omegaScore X N' ≤ omegaScore X N ↔ redDistance X N ≤ redDistance X N' := by
  rw [distance_identity, distance_identity, h]
  constructor <;> intro hh <;> linarith

omit [Fintype V] in
/-- Hoffman fails precisely at the stated imbalance of boundary terms.
The cut and all terminal placements are unrestricted. -/
theorem violates_iff (X : K3FractionalFlow tail head I) (N : A → ℤ) (S : Finset V) :
    violates X N S ↔ imbalance X N S := by
  let p := X.normalized 2
  have hb : ((∑ v ∈ S, endpointBalance I.source (I.terminal 2) 1 v : ℤ) : ℝ) =
      (∑ a ∈ outCut tail head S, p a) - ∑ a ∈ inCut tail head S, p a := by
    rw [← crossing_identity, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [endpointBalance_one_cast, X.div_normalized]
  unfold violates imbalance
  rw [← Int.cast_lt (R := ℝ), hb, Int.cast_sub, Int.cast_sum, Int.cast_sum]
  have hout : (∑ a ∈ outCut tail head S, p a * (1 - (labelUpper N a : ℝ))) -
      (∑ a ∈ outCut tail head S, (1-p a) * (labelUpper N a : ℝ)) =
      (∑ a ∈ outCut tail head S, p a) - ∑ a ∈ outCut tail head S, (labelUpper N a : ℝ) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hin : (∑ a ∈ inCut tail head S, (1-p a) * (labelLower X N a : ℝ)) -
      (∑ a ∈ inCut tail head S, p a * (1 - (labelLower X N a : ℝ))) =
      (∑ a ∈ inCut tail head S, (labelLower X N a : ℝ)) - ∑ a ∈ inCut tail head S, p a := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  unfold p at *
  constructor <;> intro hh <;> linarith

theorem Cap.label_iff_no_imbalance (h : Cap X N) :
    Label X N ↔ ∀ S, ¬ imbalance X N S := by
  simp_rw [← violates_iff, violates, not_lt]
  rw [h.label_iff_fractional]
  constructor
  · rintro ⟨z, hz, hd⟩ S
    rw [← Int.cast_le (R := ℝ), Int.cast_sum, Int.cast_sub, Int.cast_sum, Int.cast_sum]
    simp_rw [← hd]
    rw [crossing_identity]
    exact sub_le_sub (Finset.sum_le_sum (fun a _ => (hz a).2))
      (Finset.sum_le_sum (fun a _ => (hz a).1))
  · intro hc
    obtain ⟨r, hr, hd⟩ := boundedTransshipment_of_cut tail head
      (fun a => (h.bounds a).2.1) (by simp [sum_endpointBalance]) hc
    refine ⟨fun a => (r a : ℝ), ?_, ?_⟩
    · intro a
      dsimp
      exact_mod_cast hr a
    · intro v
      rw [div_intCast, hd]

end Msverify.K3.Q2.Selectors
