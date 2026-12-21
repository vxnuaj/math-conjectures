import StepEntropy

noncomputable section
open Finset Real
namespace Mass.Step
open Info Block

/-- Each quantile step asks for a new statistic after its parent statistic
is known. The relation R contains the remaining convex requirements. -/
structure System (α β γ J : Type) where
  B : Finset α
  f : α → β
  μ : β → ℝ
  U : Finset γ
  edges : Finset J
  parent : J → α → ℤ
  child : J → α → ℤ
  pair : J → γ → ℤ × ℤ
  R : (α → ℝ) → (γ → ℝ) → Prop

namespace System
variable {α β γ J : Type} [DecidableEq β]
  {F : System α β γ J} {p : α → ℝ} {q : γ → ℝ} {j : J}
  {S T : Finset ℝ} {w u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

abbrev valid (F : System α β γ J) (p : α → ℝ) := Valid F.B p F.f F.μ

def closed (F : System α β γ J) : Prop :=
  ∀ (T : Finset ℝ) (u : ℝ → ℝ) (P : ℝ → α → ℝ) (Q : ℝ → γ → ℝ),
    OnSet T u → (∀ t ∈ T, F.R (P t) (Q t)) → F.R (mix T u P) (mix T u Q)

def know (F : System α β γ J) (p : α → ℝ) (j : J) :=
  fixed p F.f (F.parent j) ∧ fixed p F.f (F.child j)

def resolves (F : System α β γ J) : Prop :=
  ∀ p, F.valid p →
    (∀ j ∈ F.edges, fixed p F.f (F.parent j) → fixed p F.f (F.child j)) →
    fixed p F.f id ∧ ∀ j ∈ F.edges, F.know p j

def rounded (F : System α β γ J) (p : α → ℝ) (j : J) (s : ℝ) :=
  (bump s (mean F.B p (F.parent j)),bump s (mean F.B p (F.child j)))

def fee (F : System α β γ J) (q : γ → ℝ) (j : J) := charge F.U q (F.pair j)

structure Safe (F : System α β γ J) (S : Finset ℝ) (w : ℝ → ℝ)
    (p : α → ℝ) (q : γ → ℝ) : Prop where
  law : OnSet F.U q
  relation : F.R p q
  keeps : ∀ j ∈ F.edges, F.know p j →
    push F.U q (F.pair j) = push S w (F.rounded p j)

def via (F : System α β γ J) (p : α → ℝ) (a : α → ℤ) (k : β → ℝ → ℤ) :=
  branch F.B p F.f a k

theorem inheritKnow (d : F.know p j) (a : α → ℤ) (k : β → ℝ → ℤ) (t : ℝ) :
    F.know (F.via p a k t) j :=
  ⟨fixedInherit d.1 (fun _ e => (branchSupport e).1),
    fixedInherit d.2 (fun _ e => (branchSupport e).1)⟩

theorem same (hp : F.valid p) (h : JointCuts F.B p F.f a T u k)
    {t : ℝ} (ht : t ∈ T) {g : α → ℤ} (d : fixed p F.f g) :
    mean F.B (F.via p a k t) g = mean F.B p g :=
  meanFixed (branchPush hp.law h ht) (fun _ e => (branchSupport e).1) d

theorem viaPair (hp : F.valid p) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p a k t) (v t))
    (hj : j ∈ F.edges) (d : F.know p j) {t : ℝ} (ht : t ∈ T) :
    push F.U (v t) (F.pair j) = push S w (F.rounded p j) := by
  rw [(hv t ht).keeps j hj (inheritKnow d _ _ _)]
  exact pushCongr fun s _ _ => by rw [rounded,rounded,same hp h ht d.1,same hp h ht d.2]

theorem combine (hc : F.closed) (hp : F.valid p) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p a k t) (v t)) :
    F.Safe S w p (mix T u v) := by
  refine ⟨mixLaw h.cuts.law (fun t ht => (hv t ht).law),?_,?_⟩
  · have e := hc T u (F.via p a k) v h.cuts.law (fun t ht => (hv t ht).relation)
    rwa [via,branchMix hp.law h] at e
  intro j hj d
  rw [mix_push]
  exact mixSame h.cuts.law fun t ht => viaPair hp h hv hj d ht

omit [DecidableEq β] in
theorem chargeEq {q' : γ → ℝ} (hq : OnSet F.U q) (j : J)
    (e : push F.U q (F.pair j) = push F.U q' (F.pair j)) :
    F.fee q j = F.fee q' j := by
  rw [fee,fee,charge,charge,entSame e,entSame (pushSame hq e Prod.fst)]

end System
end Mass.Step
