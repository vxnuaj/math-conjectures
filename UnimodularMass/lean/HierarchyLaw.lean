import HierarchyOrder
/-! A concrete finite hierarchy theorem. Each scenario can use its own
integer intervals at all nodes. The output respects their mean endpoints.
Convex comparisons hold for every subtotal simultaneously. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ} {f : α → β}
  {μ : β → ℝ} {X₀ : α → I → ℤ} {R : (α → ℝ) → (γ → ℝ) → Prop}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ}

open Block
variable {l u : Finset I → ℤ}

def feasible (F : Finset (Fork I)) (tag : I → κ) (d : κ → ℤ) (l u : Finset I → ℤ) :=
  (Icc (fun i => l {i}) (fun i => u {i})).filter fun y =>
    (∀ i, read y (byLabel tag i) = d i) ∧
    ∀ A ∈ nodes univ F, l A ≤ read y A ∧ read y A ≤ u A

theorem coversBox (t : Tree univ F)
    (a : ∀ A ∈ nodes univ F, (l A:ℝ) ≤ value z A ∧ value z A ≤ (u A:ℝ)) :
    covers (feasible F tag d l u) id tag d z F := by
  intro y hy
  have m (A) (hA : A ∈ nodes univ F) : l A ≤ read y A ∧ read y A ≤ u A :=
    ⟨(Int.le_floor.mpr (a A hA).1).trans (hy.2 A hA).1,
      (hy.2 A hA).2.trans (Int.ceil_le.mpr (a A hA).2)⟩
  have e (i) : l {i} ≤ y i ∧ y i ≤ u {i} := by simpa [read] using m _ (t.contains (mem_univ i))
  exact ⟨y,mem_filter.mpr ⟨mem_Icc.mpr ⟨fun i => (e i).1,fun i => (e i).2⟩,hy.1,m⟩,rfl⟩

theorem scenarioMean (v : Valid B p f μ) (g : β → ℤ) :
    ∑ x ∈ B, p x * (g (f x):ℝ) = mean (B.image f) μ g := by
  rw [mean,← v.demand]
  exact (expect B p f (fun y => (g y:ℝ))).symm

omit [DecidableEq I] [Fintype I] in
theorem scenarioBounds {a b : β → ℤ} (v : Valid B p f μ) (A : Finset I)
    (h : ∀ x ∈ B, a (f x) ≤ read (X₀ x) A ∧ read (X₀ x) A ≤ b (f x)) :
    mean (B.image f) μ a ≤ value (avg B p X₀) A ∧
      value (avg B p X₀) A ≤ mean (B.image f) μ b := by
  rw [← scenarioMean v,← scenarioMean v,← nodeAvg]
  exact ⟨sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h x hx).1) (v.law.nn x)),
    sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (Int.cast_le.mpr (h x hx).2) (v.law.nn x))⟩

theorem balance (j : κ) (hn : sized tag n) (t : Tree univ F)
    (s : separates B f X₀) (hp : Valid B p f μ)
    {D : κ → β → ℤ} {L U : Finset I → β → ℤ}
    (e : ∀ x ∈ B, ∀ i, read (X₀ x) (byLabel tag i) = D i (f x))
    (m : ∀ i, mean (B.image f) μ (D i) = (d i:ℝ))
    (v : ∀ x ∈ B, ∀ A ∈ nodes univ F, L A (f x) ≤ read (X₀ x) A ∧ read (X₀ x) A ≤ U A (f x))
    (a : ∀ A ∈ nodes univ F, mean (B.image f) μ (L A) = (l A:ℝ) ∧
      mean (B.image f) μ (U A) = (u A:ℝ)) :
    ∃ Q, OnSet (feasible F tag d l u) Q ∧
      dominates B (feasible F tag d l u) (nodes univ F) (atNode X₀) (atNode id) p Q ∧
      cond B p f - loss n j ≤ Hfin (feasible F tag d l u) Q := by
  have r : determined B f X₀ := by
    intro x hx y hy h
    have eq (z) (hz : z ∈ B) : read (X₀ z) univ = ∑ i, D i (f z) :=
      (sum_fiberwise univ tag (X₀ z)).symm.trans (sum_congr rfl fun i _ => e z hz i)
    rw [eq x hx,eq y hy,h]
  apply subtotal (d := d) j hn t r s hp
  intro q hq
  constructor
  · intro i
    rw [← m,← scenarioMean hq,← nodeAvg]
    exact sum_congr rfl fun x hx => by rw [atNode,e x hx i]
  apply coversBox t
  intro A hA
  rw [← (a A hA).1,← (a A hA).2]
  exact scenarioBounds hq A fun x hx => v x hx A hA
end Mass.Hierarchy
