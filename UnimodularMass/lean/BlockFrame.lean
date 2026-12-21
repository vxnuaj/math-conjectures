import BlockGain
noncomputable section
open Finset Real
namespace Mass.Block
open Info

/-- p is a law on inputs B with demand f. The output law on U has
observable Y and column projections Z. R can express further convex
restrictions on the input and output. -/
structure Frame (α β γ η I J : Type) where
  B : Finset α
  f : α → β
  μ : β → ℝ
  g : J → I → α → ℤ
  S : Finset ℝ
  w : ℝ → ℝ
  U : Finset γ
  Y : γ → η
  Z : J → η → I → ℤ
  R : (α → ℝ) → (γ → ℝ) → Prop

namespace Frame
variable {α β γ η I J : Type} [DecidableEq β] [DecidableEq η] [Fintype I]
  {F : Frame α β γ η I J} {p : α → ℝ} {q : γ → ℝ} {j : J} {i : I}
  {T : Finset ℝ} {u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

abbrev ok (F : Frame α β γ η I J) (p : α → ℝ) := Valid F.B p F.f F.μ
abbrev fine (F : Frame α β γ η I J) := Offsets F.B F.f F.μ F.g F.S F.w

def closed (F : Frame α β γ η I J) : Prop :=
  ∀ (T : Finset ℝ) (u : ℝ → ℝ) (P : ℝ → α → ℝ) (Q : ℝ → γ → ℝ),
    OnSet T u → (∀ t ∈ T, F.R (P t) (Q t)) → F.R (mix T u P) (mix T u Q)

def full (F : Frame α β γ η I J) (p : α → ℝ) (j : J) :=
  ∀ i, fixed p F.f (F.g j i)

def rounded (F : Frame α β γ η I J) (p : α → ℝ) (j : J) (s : ℝ) (i : I) :=
  bump s (mean F.B p (F.g j i))

def measure (F : Frame α β γ η I J) (p : α → ℝ) (j : J) :=
  push F.S F.w (F.rounded p j)

def proj (F : Frame α β γ η I J) (j : J) := F.Z j ∘ F.Y

def image (F : Frame α β γ η I J) (j : J) := F.U.image (F.proj j)

def column (F : Frame α β γ η I J) (q : γ → ℝ) (j : J) := push F.U q (F.proj j)

def score (F : Frame α β γ η I J) (q : γ → ℝ) := H F.U q F.Y

def charge (F : Frame α β γ η I J) (q : γ → ℝ) (j : J) := H F.U q (F.proj j)

structure Safe (F : Frame α β γ η I J) (p : α → ℝ) (q : γ → ℝ) : Prop where
  law : OnSet F.U q
  relation : F.R p q
  keeps : ∀ j, F.full p j → F.column q j = F.measure p j

def via (F : Frame α β γ η I J) (p : α → ℝ) (a : α → ℤ) (k : β → ℝ → ℤ) :=
  branch F.B p F.f a k

omit [DecidableEq η] [Fintype I] in
theorem viaFixed {b : α → ℤ} (d : fixed p F.f b) (a : α → ℤ) (k : β → ℝ → ℤ) (t : ℝ) :
    fixed (F.via p a k t) F.f b :=
  fixedInherit d (fun _ e => (branchSupport e).1)

omit [DecidableEq η] [Fintype I] in
theorem viaFull (d : F.full p j) (a : α → ℤ) (k : β → ℝ → ℤ) (t : ℝ) :
    F.full (F.via p a k t) j :=
  fun i => viaFixed (F := F) (d i) a k t

omit [DecidableEq η] [Fintype I] in
theorem viaRounded (hp : F.ok p) (h : JointCuts F.B p F.f a T u k)
    {t : ℝ} (ht : t ∈ T) (d : fixed p F.f (F.g j i)) (s : ℝ) :
    F.rounded (F.via p a k t) j s i = F.rounded p j s i :=
  congrArg (bump s) (meanFixed (branchPush hp.law h ht)
    (fun _ e => (branchSupport e).1) d)

omit [DecidableEq η] in
theorem viaColumn (hp : F.ok p) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe (F.via p a k t) (v t)) (d : F.full p j)
    {t : ℝ} (ht : t ∈ T) : F.column (v t) j = F.measure p j := by
  rw [(hv _ ht).keeps j (viaFull d _ _ _)]
  have e : F.rounded (F.via p a k t) j = F.rounded p j :=
    funext fun s => funext fun i => viaRounded hp h ht (d i) s
  rw [measure,e]
  rfl

omit [DecidableEq η] in
theorem safeMix (hc : F.closed) (hp : F.ok p) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe (F.via p a k t) (v t)) : F.Safe p (mix T u v) := by
  refine ⟨mixLaw h.cuts.law (fun t ht => (hv _ ht).law),?_,?_⟩
  · have a' := hc T u (F.via p a k) v h.cuts.law (fun t ht => (hv _ ht).relation)
    rwa [via,branchMix hp.law h] at a'
  intro j d
  rw [column,mix_push]
  exact mixSame h.cuts.law fun t ht => viaColumn hp h hv d ht

omit [DecidableEq η] in
theorem viaCharge (hp : F.ok p) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe (F.via p a k t) (v t)) (d : F.full p j)
    {t : ℝ} (ht : t ∈ T) (hm : F.Safe p q) : F.charge (v t) j = F.charge q j :=
  entSame ((viaColumn hp h hv d ht).trans (hm.keeps j d).symm)
end Frame
end Mass.Block
