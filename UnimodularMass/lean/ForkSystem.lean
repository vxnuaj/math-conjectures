import ForkOutput
/-! A hierarchy gives a system of quantile steps. Each recorded
child fixes its sibling once their common parent is known. -/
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

def atNode (X₀ : α → I → ℤ) (A : Finset I) (x : α) := read (X₀ x) A

def avg (B : Finset α) (p : α → ℝ) (X₀ : α → I → ℤ) (i : I) :=
  mean B p (fun x => X₀ x i)

def system (B : Finset α) (f : α → β) (μ : β → ℝ) (C : Finset γ)
    (F : Finset (Fork I)) (X₀ : α → I → ℤ) (Y : γ → I → ℤ)
    (R : (α → ℝ) → (γ → ℝ) → Prop) : Step.System α β γ (Fork I) :=
  ⟨B,f,μ,C,F,fun k => atNode X₀ (k.1 ∪ k.2),fun k => atNode X₀ k.1,
    fun k => sample k ∘ Y,R⟩

omit [DecidableEq I] in
theorem nodeAvg (B : Finset α) (p : α → ℝ) (X₀ : α → I → ℤ) (A : Finset I) :
    mean B p (atNode X₀ A) = value (avg B p X₀) A := by
  simp only [mean,atNode,read,Int.cast_sum,mul_sum,value,avg]
  rw [sum_comm]

omit [DecidableEq β] in
theorem known (t : Tree U F) (r : fixed p f (atNode X₀ U))
    (ready : ∀ k ∈ F, fixed p f (atNode X₀ (k.1 ∪ k.2)) → fixed p f (atNode X₀ k.1)) :
    ∀ A ∈ nodes U F, fixed p f (atNode X₀ A) := by
  induction t with
  | leaf i => simpa [leafNodes] using r
  | @branch U V F G l t d a b =>
    have one := ready (U,V) (mem_insert_self _ _) r
    have two : fixed p f (atNode X₀ V) := by
      intro x hx y hy e
      have h := r x hx y hy e
      have k := one x hx y hy e
      simp only [atNode,read_union d] at h k ⊢
      omega
    have m := a one (fun k hk => ready k (mem_insert_of_mem (mem_union_left _ hk)))
    have n := b two (fun k hk => ready k (mem_insert_of_mem (mem_union_right _ hk)))
    rw [branchNodes]
    intro A h
    rw [mem_insert,mem_union] at h
    rcases h with rfl|h|h
    · exact r
    · exact m A h
    exact n A h

variable [Fintype I]

def separates (B : Finset α) (f : α → β) (X₀ : α → I → ℤ) :=
  ∀ x ∈ B, ∀ y ∈ B, f x = f y → X₀ x = X₀ y → x = y

def determined (B : Finset α) (f : α → β) (X₀ : α → I → ℤ) :=
  ∀ x ∈ B, ∀ y ∈ B, f x = f y → read (X₀ x) univ = read (X₀ y) univ

omit [DecidableEq γ] in
theorem resolves (t : Tree univ F) (r : determined B f X₀) (s : separates B f X₀) :
    (system B f μ C F X₀ Y R).resolves := by
  intro p hp ready
  have mem (x) (hx : p x ≠ 0) : x ∈ B := by_contra fun e => hx (hp.law.off x e)
  have a : fixed p f (atNode X₀ univ) :=
    fun x hx y hy e => r x (mem x hx) y (mem y hy) e
  have b := known t a ready
  constructor
  · intro x hx y hy e
    apply s x (mem x hx) y (mem y hy) e
    funext i
    simpa [atNode,read] using b _ (t.contains (mem_univ i)) x hx y hy e
  intro k hk
  have h := t.children hk
  exact ⟨b _ h.2.2.1,b _ h.1⟩

omit [DecidableEq γ] [Fintype I] in
theorem exactSystem (h : Offsets B f μ (fun A (_ : Unit) => atNode X₀ A) S w) :
    (system B f μ C F X₀ Y R).Exact S w :=
  ⟨h.cuts,fun _ hp k _ a => h.exactMean hp k.1 () a⟩

omit [Fintype I] in
theorem exactNodes (h : Offsets B f μ (fun A (_ : Unit) => atNode X₀ A) S w)
    (hp : Valid B p f μ) (r : fixed p f id) : exactOn S w (avg B p X₀) U F := by
  intro A _
  rw [← nodeAvg]
  exact h.exactMean hp A () fun x hx y hy eq => congrArg (atNode X₀ A) (r x hx y hy eq)

end Mass.Hierarchy
