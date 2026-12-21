import BlockFrame
noncomputable section
open Finset Real
namespace Mass.Block
open Info
namespace Frame
variable {α β γ η I J : Type} [DecidableEq β] [DecidableEq η] [Fintype I]
  {F : Frame α β γ η I J} {p : α → ℝ} {q : γ → ℝ} {j : J} {i : I}
  {T : Finset ℝ} {u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

abbrev Kernel (I : Type) := ℝ → (I → ℤ) → ℝ

structure ColumnLaw (F : Frame α β γ η I J) (p : α → ℝ) (q : γ → ℝ) (j : J)
    (V : Kernel I) : Prop where
  law : ∀ s ∈ F.S, OnSet (F.image j) (V s)
  marginal : mix F.S F.w V = F.column q j
  known : ∀ i, fixed p F.f (F.g j i) → ∀ s ∈ F.S, ∀ z, V s z ≠ 0 → z i = F.rounded p j s i

def avg (F : Frame α β γ η I J) (j : J) (V : Kernel I) :=
  ∑ s ∈ F.S, F.w s * Hfin (F.image j) (V s)

omit [DecidableEq η] in
theorem completed (hf : F.fine) (d : F.full p j) (hq : F.Safe p q) :
    F.ColumnLaw p q j (fun s => point (F.rounded p j s)) := by
  refine ⟨fun s hs => pointLaw ?_,(mixPoint _ _ _).trans (hq.keeps j d).symm,?_⟩
  · have e : 0 < F.measure p j (F.rounded p j s) :=
      (hf.cuts.pos s hs).trans_le (lePush hf.cuts.law (F.rounded p j) hs)
    rw [← hq.keeps j d] at e
    by_contra bad
    exact e.ne' ((pushLaw hq.law (F.proj j)).off _ bad)
  intro i _ s _ z hz
  have e : F.rounded p j s = z := by
    by_contra bad
    exact hz (if_neg bad)
  exact congrFun e.symm i

variable {V : ℝ → Kernel I}

def fused (T : Finset ℝ) (u : ℝ → ℝ) (V : ℝ → Kernel I) : Kernel I :=
  fun s => mix T u (fun t => V t s)

omit [DecidableEq η] in
theorem fuse (hp : F.ok p) (h : JointCuts F.B p F.f a T u k)
    (hV : ∀ t ∈ T, F.ColumnLaw (F.via p a k t) (v t) j (V t)) :
    F.ColumnLaw p (mix T u v) j (fused T u V) := by
  refine ⟨fun s hs => mixLaw h.cuts.law (fun t ht => (hV t ht).law _ hs),?_,?_⟩
  · unfold fused
    rw [← mixSwap,column,mix_push]
    funext z
    apply sum_congr rfl
    intro t ht
    exact congrArg (u t * ·) (congrFun (hV _ ht).marginal z)
  intro i d s hs z hz
  by_contra e
  apply hz
  apply sum_eq_zero
  intro t ht
  have z0 : V t s z = 0 := by
    by_contra n
    exact e (((hV t ht).known i (viaFixed (F := F) d a k t) s hs z n).trans
      (viaRounded hp h ht d s))
  exact mul_eq_zero_of_right _ z0

omit [DecidableEq η] in
theorem dropOffset (hf : F.fine) {L : Kernel I} (h : F.ColumnLaw p q j L) :
    F.avg j L ≤ F.charge q j := by
  have e := entropyConcave hf.cuts.law h.law
  rw [h.marginal] at e
  exact e

omit [DecidableEq η] in
theorem offsetGain (hf : F.fine) (hp : F.ok p)
    (h : JointCuts F.B p F.f (F.g j i) T u k)
    (hV : ∀ t ∈ T, F.ColumnLaw (F.via p (F.g j i) k t) (v t) j (V t)) :
    ∑ y ∈ support F.B p F.f, push F.B p F.f y * H T u (k y) ≤
      F.avg j (fused T u V) - ∑ t ∈ T, u t * F.avg j (V t) := by
  let r := average (support F.B p F.f) (push F.B p F.f) k
  have m (t) (ht : t ∈ T) : mean F.B (F.via p (F.g j i) k t) (F.g j i) = r t :=
    branchMean hp.law h ht
  have eq (t) (ht : t ∈ T) : ∑ s ∈ F.S, F.w s * (bump s (r t):ℝ) = r t := by
    rw [← m t ht]
    exact hf.exactMean (validBranch hp h ht) j i (branchFixed _ _ _ _ _ _)
  have a' (s) (hs : s ∈ F.S) : H T u (fun t => bump s (r t)) ≤
      Hfin (F.image j) (fused T u V s) - ∑ t ∈ T, u t * Hfin (F.image j) (V t s) := by
    apply deterministicGain h.cuts.law (fun t ht => (hV t ht).law s hs) (fun z => z i)
    intro t ht z nz
    rw [← m t ht]
    exact (hV t ht).known i (branchFixed _ _ _ _ _ _) s hs z nz
  refine (offsetEntropy h.cuts.law (suppLaw hp.law _) h.order hf.cuts eq).trans ?_
  have b := sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (a' s hs) (hf.cuts.law.nn s)
  simp only [mul_sub,sum_sub_distrib,mul_sum] at b
  refine b.trans (le_of_eq ?_)
  simp only [avg,mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
end Frame
end Mass.Block
