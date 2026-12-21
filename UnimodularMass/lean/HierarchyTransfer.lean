import ForkSystem
/-! Transport via the subtree entropy budget. The relation between the
input and the output law may include simultaneous convex comparisons. -/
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

omit [DecidableEq γ] [DecidableEq β] in
theorem stepCost (hq : OnSet C Q)
    (h : ∀ k ∈ F, push C Q (sample k ∘ Y) = push S w (common (avg B p X₀) k)) :
    (system B f μ C F X₀ Y R).cost Q F = budget S w (avg B p X₀) F := by
  refine sum_congr rfl fun k hk => ?_
  change Step.charge C Q (sample k ∘ Y) = Step.charge S w (common (avg B p X₀) k)
  rw [Step.charge,Step.charge,entSame (h k hk),entSame (pushSame hq (h k hk) Prod.fst)]

omit [DecidableEq γ] [DecidableEq β] in
theorem stepSafe (hq : OnSet C Q) (hr : R p Q)
    (h : ∀ k ∈ F, push C Q (sample k ∘ Y) = push S w (common (avg B p X₀) k)) :
    (system B f μ C F X₀ Y R).Safe S w p Q := by
  refine ⟨hq,hr,fun k hk _ => ?_⟩
  change push C Q (sample k ∘ Y) = push S w
    (observe (mean B p (atNode X₀ (k.1 ∪ k.2))) (mean B p (atNode X₀ k.1)))
  rw [nodeAvg,nodeAvg]
  exact h k hk

def jointConvex (R : (α → ℝ) → (γ → ℝ) → Prop) :=
  ∀ (T : Finset ℝ) (u : ℝ → ℝ) (P : ℝ → α → ℝ) (Q : ℝ → γ → ℝ),
    OnSet T u → (∀ t ∈ T, R (P t) (Q t)) → R (mix T u P) (mix T u Q)

variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ} {q : Finset I → ℝ}

/-- At a terminal history only the averages of the leaf data are needed.
Exact quotas are required at such averages. Label totals do not have to be
fixed in every input scenario if they are known by some other argument. -/
theorem transfer [Nonempty γ] (j : κ) (hn : sized tag n) (t : Tree univ F)
    (r : determined B f X₀) (s : separates B f X₀) (hc : jointConvex R)
    (hp : Valid B p f μ)
    (endpt : ∀ p, Valid B p f μ → fixed p f id →
      ∃ d, quota tag (avg B p X₀) d ∧ covers C Y tag d (avg B p X₀) F ∧
        ∀ Q, Matches C Q Y tag d (avg B p X₀) F → R p Q) :
    ∃ Q, OnSet C Q ∧ R p Q ∧ cond B p f - loss n j ≤ Hfin C Q := by
  obtain ⟨S,w,hw⟩ := offsets B f μ (fun A (_ : Unit) => atNode X₀ A)
  let D := system B f μ C F X₀ Y R
  have v : D.valid p := hp
  have e : D.Exact S w := exactSystem hw
  have ready : D.resolves := resolves t r s
  have leaf (a) (ha : D.valid a) (d : fixed a D.f id) (_ : ∀ k ∈ D.edges, D.know a k) :
      ∃ Q, D.Safe S w a Q ∧ D.cost Q D.edges ≤ Hfin D.U Q + loss n j := by
    obtain ⟨b,m,u,c⟩ := endpt a ha d
    obtain ⟨Q,hQ,k,l⟩ := rounded j hn hw.cuts t (exactNodes hw ha d) m u
    exact ⟨Q,stepSafe hQ.law (c Q hQ) k,
      (stepCost (R := R) (f := f) (μ := μ) hQ.law k).le.trans (sub_le_iff_le_add.mp l)⟩
  obtain ⟨Q,hQ,b⟩ := Step.System.transport ready hc e v leaf
  exact ⟨Q,hQ.law,hQ.relation,b⟩

end Mass.Hierarchy
