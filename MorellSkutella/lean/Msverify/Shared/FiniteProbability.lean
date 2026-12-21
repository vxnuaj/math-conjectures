/-
# FiniteProbability.lean — explicit finite convex combinations

The Stage 0 rounding theorems assert more than existence: the original
flow is the barycenter of finitely many certified integral or unsplittable
flows.  This file keeps those coefficients explicit and proves the
composition operation used by nested decompositions.
-/
import Mathlib

namespace Msverify

/-- A probability distribution on a finite type, represented by its exact
real coefficients. -/
structure FiniteProbability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  sum_weight : ∑ ω, weight ω = 1

namespace FiniteProbability

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

/-- Expectation of a real-valued function under a finite distribution. -/
def expectation (p : FiniteProbability Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, p.weight ω * f ω

@[simp]
theorem expectation_const (p : FiniteProbability Ω) (z : ℝ) :
    p.expectation (fun _ => z) = z := by
  rw [expectation]
  calc
    (∑ ω, p.weight ω * z) = (∑ ω, p.weight ω) * z := by
      rw [Finset.sum_mul]
    _ = z := by rw [p.sum_weight, one_mul]

theorem expectation_nonneg (p : FiniteProbability Ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ p.expectation f := by
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (hf ω)

/-- The point mass at `chosen`. -/
noncomputable def pure [DecidableEq Ω] (chosen : Ω) :
    FiniteProbability Ω where
  weight := fun ω => if ω = chosen then 1 else 0
  nonneg := by
    intro ω
    split_ifs <;> positivity
  sum_weight := by simp

@[simp]
theorem pure_weight [DecidableEq Ω] (chosen ω : Ω) :
    (pure chosen).weight ω = if ω = chosen then 1 else 0 := rfl

@[simp]
theorem pure_expectation [DecidableEq Ω] (chosen : Ω) (f : Ω → ℝ) :
    (pure chosen).expectation f = f chosen := by
  simp [expectation]

/-- Convexly mix two finite distributions on the same type. -/
def mix (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p q : FiniteProbability Ω) : FiniteProbability Ω where
  weight := fun ω => α * p.weight ω + (1 - α) * q.weight ω
  nonneg := by
    intro ω
    exact add_nonneg
      (mul_nonneg hα₀ (p.nonneg ω))
      (mul_nonneg (sub_nonneg.mpr hα₁) (q.nonneg ω))
  sum_weight := by
    classical
    rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [p.sum_weight, q.sum_weight]
    ring

@[simp]
theorem mix_weight (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p q : FiniteProbability Ω) (ω : Ω) :
    (mix α hα₀ hα₁ p q).weight ω =
      α * p.weight ω + (1 - α) * q.weight ω := rfl

theorem expectation_mix (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (p q : FiniteProbability Ω) (f : Ω → ℝ) :
    (mix α hα₀ hα₁ p q).expectation f =
      α * p.expectation f + (1 - α) * q.expectation f := by
  classical
  unfold expectation
  calc
    (∑ ω,
        (α * p.weight ω + (1 - α) * q.weight ω) * f ω) =
        ∑ ω, (α * (p.weight ω * f ω) +
          (1 - α) * (q.weight ω * f ω)) := by
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = α * ∑ ω, p.weight ω * f ω +
          (1 - α) * ∑ ω, q.weight ω * f ω := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Push a finite distribution forward along an arbitrary function. -/
def map [DecidableEq Γ] (p : FiniteProbability Ω) (f : Ω → Γ) :
    FiniteProbability Γ where
  weight := fun γ => ∑ ω, if f ω = γ then p.weight ω else 0
  nonneg := by
    intro γ
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact p.nonneg ω
    · exact le_rfl
  sum_weight := by
    classical
    calc
      (∑ γ, ∑ ω, if f ω = γ then p.weight ω else 0) =
          ∑ ω, ∑ γ, if f ω = γ then p.weight ω else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ ω, p.weight ω := by
        apply Finset.sum_congr rfl
        intro ω _
        simp
      _ = 1 := p.sum_weight

@[simp]
theorem map_weight [DecidableEq Γ]
    (p : FiniteProbability Ω) (f : Ω → Γ) (γ : Γ) :
    (p.map f).weight γ =
      ∑ ω, if f ω = γ then p.weight ω else 0 := rfl

theorem expectation_map [DecidableEq Γ] (p : FiniteProbability Ω)
    (f : Ω → Γ) (g : Γ → ℝ) :
    (p.map f).expectation g = p.expectation (fun ω => g (f ω)) := by
  classical
  unfold expectation
  change
    (∑ γ, (∑ ω, if f ω = γ then p.weight ω else 0) * g γ) =
      ∑ ω, p.weight ω * g (f ω)
  calc
    (∑ γ, (∑ ω, if f ω = γ then p.weight ω else 0) * g γ) =
        ∑ γ, ∑ ω,
          if f ω = γ then p.weight ω * g γ else 0 := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> ring
    _ = ∑ ω, ∑ γ,
          if f ω = γ then p.weight ω * g γ else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ ω, p.weight ω * g (f ω) := by
      apply Finset.sum_congr rfl
      intro ω _
      simp

theorem exists_positive_of_map_weight_pos
    [DecidableEq Γ] (p : FiniteProbability Ω) (f : Ω → Γ) {γ : Γ}
    (hγ : 0 < (p.map f).weight γ) :
    ∃ ω, f ω = γ ∧ 0 < p.weight ω := by
  classical
  rw [map_weight] at hγ
  obtain ⟨ω, _, hterm⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun ω _ => by
      split_ifs
      · exact p.nonneg ω
      · exact le_rfl)).mp hγ
  by_cases h : f ω = γ
  · exact ⟨ω, h, by simpa [h] using hterm⟩
  · simp [h] at hterm

/-- Flatten a finite distribution whose points each carry another
distribution on the same output type. -/
def bind (p : FiniteProbability Ω)
    (kernel : Ω → FiniteProbability Γ) : FiniteProbability Γ where
  weight := fun γ => ∑ ω, p.weight ω * (kernel ω).weight γ
  nonneg := by
    intro γ
    exact Finset.sum_nonneg fun ω _ =>
      mul_nonneg (p.nonneg ω) ((kernel ω).nonneg γ)
  sum_weight := by
    classical
    calc
      (∑ γ, ∑ ω, p.weight ω * (kernel ω).weight γ) =
          ∑ ω, ∑ γ, p.weight ω * (kernel ω).weight γ := by
        rw [Finset.sum_comm]
      _ = ∑ ω, p.weight ω * ∑ γ, (kernel ω).weight γ := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [Finset.mul_sum]
      _ = ∑ ω, p.weight ω := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [(kernel ω).sum_weight, mul_one]
      _ = 1 := p.sum_weight

@[simp]
theorem bind_weight (p : FiniteProbability Ω)
    (kernel : Ω → FiniteProbability Γ) (γ : Γ) :
    (p.bind kernel).weight γ =
      ∑ ω, p.weight ω * (kernel ω).weight γ := rfl

/-- The law of total expectation for `bind`. -/
theorem expectation_bind (p : FiniteProbability Ω)
    (kernel : Ω → FiniteProbability Γ) (f : Γ → ℝ) :
    (p.bind kernel).expectation f =
      p.expectation (fun ω => (kernel ω).expectation f) := by
  classical
  unfold expectation
  calc
    (∑ γ, (∑ ω, p.weight ω * (kernel ω).weight γ) * f γ) =
        ∑ γ, ∑ ω,
          p.weight ω * ((kernel ω).weight γ * f γ) := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = ∑ ω, ∑ γ,
          p.weight ω * ((kernel ω).weight γ * f γ) := by
      rw [Finset.sum_comm]
    _ = ∑ ω, p.weight ω *
          ∑ γ, (kernel ω).weight γ * f γ := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    _ = ∑ ω, p.weight ω *
          (kernel ω).expectation f := rfl

/-- A positive flattened coefficient has a positive outer contributor and
a positive coefficient in its corresponding inner distribution. -/
theorem exists_positive_of_bind_weight_pos
    (p : FiniteProbability Ω)
    (kernel : Ω → FiniteProbability Γ) {γ : Γ}
    (hγ : 0 < (p.bind kernel).weight γ) :
    ∃ ω, 0 < p.weight ω ∧ 0 < (kernel ω).weight γ := by
  classical
  rw [bind_weight] at hγ
  obtain ⟨ω, _, hterm⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => mul_nonneg (p.nonneg ω) ((kernel ω).nonneg γ))).mp hγ
  refine ⟨ω, ?_, ?_⟩
  · nlinarith [p.nonneg ω, (kernel ω).nonneg γ]
  · nlinarith [p.nonneg ω, (kernel ω).nonneg γ]

/-- Coordinatewise barycenter equality for a finite family of points. -/
def IsBarycenter {A : Type*} (p : FiniteProbability Ω)
    (point : Ω → A → ℝ) (x : A → ℝ) : Prop :=
  ∀ a, p.expectation (fun ω => point ω a) = x a

end FiniteProbability

end Msverify
