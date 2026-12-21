import QuantileBranch
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β γ : Type} [DecidableEq β] {B : Finset α} {p q : α → ℝ}
    {T : Finset ℝ} {u : ℝ → ℝ} {f : α → β} {g : α → ℤ} {k : β → ℝ → ℤ}

theorem branchEntropy (hp : OnSet B p) (h : JointCuts B p f g T u k) :
    Hfin B p = (∑ t ∈ T, u t * Hfin B (branch B p f g k t)) +
      ∑ a ∈ support B p f, push B p f a * H T u (k a) := by
  let m (x) := push B (given B p f (f x)) g (g x)
  let v := branch B p f g k
  have point (t x) : -v t x * log (v t x) = (log (m x) - log (p x)) * v t x := by
    by_cases z : v t x = 0
    · simp [z]
    have d := branchSupport z
    have e : v t x = p x / m x := if_pos d.2
    rw [e,log_div d.1 (branchMarginal hp f g d.1).ne']
    ring
  have inner (t) (_ : t ∈ T) : u t * Hfin B (v t) =
      u t * ∑ x ∈ B, (log (m x) - log (p x)) * v t x := by
    rw [Hfin,sum_congr rfl (fun x _ => point t x)]
  have ent (a) (ha : a ∈ support B p f) : push B p f a * H T u (k a) =
      push B p f a * H B (given B p f a) g := by rw [entSame (h.dist a ha)]
  rw [sum_congr rfl ent,entropyOfGiven hp f g,sum_congr rfl inner,← mix_expect,
    show mix T u v = p from branchMix hp h,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold m
  ring

/-- A deterministic value on each occupied fiber, without choosing a default
on empty fibers. -/
def fixed (p : α → ℝ) (f : α → β) (g : α → γ) : Prop :=
  ∀ x, p x ≠ 0 → ∀ y, p y ≠ 0 → f x = f y → g x = g y

omit [DecidableEq β] in
theorem fixedInherit {g : α → γ} (d : fixed p f g) (sub : ∀ x, q x ≠ 0 → p x ≠ 0) :
    fixed q f g := fun x hx y hy => d x (sub _ hx) y (sub _ hy)

theorem branchFixed (B : Finset α) (p : α → ℝ) (f : α → β) (g : α → ℤ)
    (k : β → ℝ → ℤ) (t : ℝ) : fixed (branch B p f g k t) f g := by
  intro x hx y hy eq
  rw [← (branchSupport hx).2,← (branchSupport hy).2,eq]

theorem meanFixed (eq : push B q f = push B p f)
    (sub : ∀ x, q x ≠ 0 → p x ≠ 0) (d : fixed p f g) :
    ∑ x ∈ B, q x * (g x:ℝ) = ∑ x ∈ B, p x * (g x:ℝ) := by
  classical
  let F := fun y => if h : ∃ x, p x ≠ 0 ∧ f x = y then g h.choose else 0
  have E (x) (hx : p x ≠ 0) : F (f x) = g x := by
    have ex : ∃ y, p y ≠ 0 ∧ f y = f x := ⟨x,hx,rfl⟩
    rw [show F (f x) = _ from dif_pos ex]
    exact d _ ex.choose_spec.1 _ hx ex.choose_spec.2
  have val (r : α → ℝ) (h : ∀ x, r x ≠ 0 → p x ≠ 0) :
      ∑ x ∈ B, r x * (g x:ℝ) = ∑ y ∈ B.image f, push B r f y * (F y:ℝ) := by
    rw [expect]
    apply sum_congr rfl
    intro x _
    by_cases nx : r x = 0
    · simp [nx]
    rw [E _ (h _ nx)]
  rw [val q sub,val p (fun _ h => h),eq]

theorem branchMean (hp : OnSet B p) (h : JointCuts B p f g T u k) {t : ℝ} (ht : t ∈ T) :
    ∑ x ∈ B, branch B p f g k t x * (g x:ℝ) =
      average (support B p f) (push B p f) k t := by
  let v := branch B p f g k t
  have active : support B v f = support B p f := by
    unfold support; rw [show push B v f = _ from branchPush hp h ht]
  have e := suppExp (branchLaw hp h ht) f (fun a => (k a t:ℝ))
  rw [show support B (branch B p f g k t) f = _ from active,branchPush hp h ht] at e
  refine Eq.trans ?_ e.symm
  apply sum_congr rfl
  intro x _
  by_cases z : branch B p f g k t x = 0
  · simp [z]
  rw [(branchSupport z).2]

theorem branchMixture [DecidableEq γ] (hp : OnSet B p) (h : JointCuts B p f g T u k)
    (F : α → γ) :
    push B p F = mix T u (fun t => push B (branch B p f g k t) F) := by
  rw [← mix_push,branchMix hp h]
end Mass.Info
