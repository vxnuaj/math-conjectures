import StepSystem

noncomputable section
open Finset Real
namespace Mass.Step.System
open Info Block
variable {α β γ J : Type} [DecidableEq β]
  {F : System α β γ J} {p : α → ℝ} {q : γ → ℝ} {j : J}
  {S T : Finset ℝ} {w u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

structure Exact (F : System α β γ J) (S : Finset ℝ) (w : ℝ → ℝ) : Prop where
  cuts : Cuts S w
  meanEq : ∀ p, F.valid p → ∀ j ∈ F.edges, fixed p F.f (F.child j) →
    ∑ s ∈ S, w s * (bump s (mean F.B p (F.child j)):ℝ) = mean F.B p (F.child j)

theorem newPair (hp : F.valid p) (hj : j ∈ F.edges) (d : fixed p F.f (F.parent j))
    (h : JointCuts F.B p F.f (F.child j) T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p (F.child j) k t) (v t))
    {t} (ht : t ∈ T) :
    push F.U (v t) (F.pair j) = push S w (fun s =>
      (bump s (mean F.B p (F.parent j)),bump s (average (support F.B p F.f) (push F.B p F.f) k t))) := by
  rw [(hv t ht).keeps j hj
    ⟨fixedInherit d (fun _ e => (branchSupport e).1),branchFixed _ _ _ _ _ _⟩]
  have m : mean F.B (F.via p (F.child j) k t) (F.child j) = _ := branchMean hp.law h ht
  exact pushCongr fun s _ _ => by rw [rounded,same hp h ht d,m]

theorem scalarStep (he : F.Exact S w) (hp : F.valid p) (hj : j ∈ F.edges)
    (d : fixed p F.f (F.parent j)) (h : JointCuts F.B p F.f (F.child j) T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p (F.child j) k t) (v t)) :
    ∑ y ∈ support F.B p F.f, push F.B p F.f y * H T u (k y) ≤ F.fee (mix T u v) j := by
  let r := average (support F.B p F.f) (push F.B p F.f) k
  have eq (t) (ht : t ∈ T) : ∑ s ∈ S, w s * (bump s (r t):ℝ) = r t := by
    have m : mean F.B (F.via p (F.child j) k t) (F.child j) = r t := branchMean hp.law h ht
    rw [← m]
    exact he.meanEq _ (validBranch hp h ht) j hj (branchFixed _ _ _ _ _ _)
  refine (offsetEntropy h.cuts.law (suppLaw hp.law _) h.order he.cuts eq).trans ?_
  exact stepGain he.cuts.law h.cuts.law (fun t ht => (hv t ht).law) (F.pair j)
    (fun s => bump s (mean F.B p (F.parent j))) (fun s t => bump s (r t))
    (fun t ht => newPair hp hj d h hv ht)

theorem chargeGain (hp : F.valid p) (hj : j ∈ F.edges)
    (d : fixed p F.f (F.parent j)) (h : JointCuts F.B p F.f (F.child j) T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p (F.child j) k t) (v t)) :
    F.fee (mix T u v) j - ∑ t ∈ T, u t * F.fee (v t) j ≤
      Hfin F.U (mix T u v) - ∑ t ∈ T, u t * Hfin F.U (v t) := by
  let g := Prod.fst ∘ F.pair j
  let a (s) := bump s (mean F.B p (F.parent j))
  have eq (t) (ht : t ∈ T) : push F.U (v t) g = push S w a :=
    pushSame (hv t ht).law (newPair hp hj d h hv ht) Prod.fst
  have e : push F.U (mix T u v) g = push S w a := by
    rw [mix_push]
    exact mixSame h.cuts.law eq
  have m : ∑ t ∈ T, u t * H F.U (v t) g = H F.U (mix T u v) g := by
    rw [sum_congr rfl (fun t ht => congrArg (u t * ·) (entSame (eq t ht))),
      ← sum_mul,h.cuts.law.norm,one_mul,entSame e]
  simp only [fee,charge,mul_sub,sum_sub_distrib]
  unfold g at m
  rw [m,sub_sub_sub_cancel_right]
  exact gain h.cuts.law (fun t ht => (hv t ht).law) (F.pair j)
end Mass.Step.System
