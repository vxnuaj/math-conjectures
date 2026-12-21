import HierarchyTransfer
import OrderedRound
/-! Integer chords turn nearest-subtotal witnesses into simultaneous
convex comparisons. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {γ : Type} [DecidableEq γ] {C : Finset γ} {Y : γ → I → ℤ} {Q : γ → ℝ}
variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ} {f : α → β}
  {μ : β → ℝ} {X₀ : α → I → ℤ} {R : (α → ℝ) → (γ → ℝ) → Prop}

open Block
variable {K : Type} {D : Finset K} {u : K → α → ℤ} {v : K → γ → ℤ}

def dominates (B : Finset α) (C : Finset γ) (D : Finset K)
    (u : K → α → ℤ) (v : K → γ → ℤ) (p : α → ℝ) (Q : γ → ℝ) :=
  ∀ i ∈ D, ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ x ∈ C, φ (v i x) * Q x ≤ ∑ y ∈ B, φ (u i y) * p y

omit [DecidableEq γ] in
theorem dominatesConvex (B : Finset α) (C : Finset γ) (D : Finset K)
    (u : K → α → ℤ) (v : K → γ → ℤ) : jointConvex (dominates B C D u v) := by
  intro T a P Q h m i hi φ hφ
  rw [mix_expect,mix_expect]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (m t ht i hi φ hφ) (h.nn t)

omit [DecidableEq γ] in
theorem nearOrder (hp : OnSet B p) (hQ : OnSet C Q)
    (m : ∀ i ∈ D, Near C Q (v i) (mean B p (u i))) : dominates B C D u v p Q := by
  intro i hi g hg
  obtain ⟨t,c,lo,eq⟩ := integerLower hg ⌊mean B p (u i)⌋
  have e (x) (hx : x ∈ C) : g (v i x) * Q x = Q x * (t * (v i x:ℝ)+c) := by
    by_cases n : Q x = 0
    · simp [n]
    have b := (m i hi).small x hx n
    rw [eq _ b.1 (b.2.trans (Int.ceil_le_floor_add_one _)),mul_comm]
  rw [sum_congr rfl e]
  have a : (∑ x ∈ C, Q x * (t*(v i x:ℝ)+c)) = ∑ y ∈ B, p y * (t*(u i y:ℝ)+c) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hQ.norm,hp.norm]
    simp_rw [mul_left_comm _ t,← mul_sum,(m i hi).mean,mean]
  rw [a]
  exact sum_le_sum fun y _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (lo _) (hp.nn _)

variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ}


theorem ordered [Nonempty γ] (j : κ) (hn : sized tag n) (t : Tree univ F)
    (r : determined B f X₀) (s : separates B f X₀) (hp : Valid B p f μ)
    (a : ∀ p, Valid B p f μ → quota tag (avg B p X₀) d ∧ covers C Y tag d (avg B p X₀) F)
    (b : ∀ p, Valid B p f μ → ∀ Q, Matches C Q Y tag d (avg B p X₀) F →
      ∀ i ∈ D, Near C Q (v i) (mean B p (u i))) :
    ∃ Q, OnSet C Q ∧ dominates B C D u v p Q ∧ cond B p f - loss n j ≤ Hfin C Q := by
  apply transfer (Y := Y) j hn t r s (dominatesConvex _ _ _ _ _) hp
  intro p h _
  exact ⟨d,(a p h).1,(a p h).2,fun Q m => nearOrder h.law m.law (b p h Q m)⟩

theorem subtotal [Nonempty γ] (j : κ) (hn : sized tag n) (t : Tree univ F)
    (r : determined B f X₀) (s : separates B f X₀) (hp : Valid B p f μ)
    (a : ∀ p, Valid B p f μ → quota tag (avg B p X₀) d ∧ covers C Y tag d (avg B p X₀) F) :
    ∃ Q, OnSet C Q ∧ dominates B C (nodes univ F) (atNode X₀) (atNode Y) p Q ∧
      cond B p f - loss n j ≤ Hfin C Q := by
  apply ordered j hn t r s hp a
  intro p' _ Q m A hA
  rw [nodeAvg]
  exact m.near A hA

end Mass.Hierarchy
