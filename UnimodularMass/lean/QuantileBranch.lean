import Disintegrate
noncomputable section
open Finset Real
namespace Mass.Info
variable {α β : Type} [DecidableEq β] {B : Finset α} {p : α → ℝ}
    {T : Finset ℝ} {u : ℝ → ℝ} {f : α → β} {g : α → ℤ} {k : β → ℝ → ℤ}

def branch (B : Finset α) (p : α → ℝ) (f : α → β) (g : α → ℤ)
    (k : β → ℝ → ℤ) (t : ℝ) (x : α) :=
  if k (f x) t = g x then p x / push B (given B p f (f x)) g (g x) else 0

theorem branchSupport {t : ℝ} {x : α} (h : branch B p f g k t x ≠ 0) :
    p x ≠ 0 ∧ k (f x) t = g x := by
  unfold branch at h
  split at h
  · rename_i e
    exact ⟨fun z => h (by rw [z,zero_div]),e⟩
  contradiction

theorem branchMarginal (hp : OnSet B p) (f : α → β) (g : α → ℤ) {x : α} (hx : p x ≠ 0) :
    0 < push B (given B p f (f x)) g (g x) := by
  have a : given B p f (f x) x ≠ 0 := by
    rw [given,if_pos rfl]
    exact div_ne_zero hx (pushPos hp f hx).ne'
  exact pushPos (givenLaw hp (inSupport hp f hx)) g a

theorem branchNN (hp : OnSet B p) (f : α → β) (g : α → ℤ) (k : β → ℝ → ℤ)
    (t : ℝ) (x : α) : 0 ≤ branch B p f g k t x := by
  by_cases z : branch B p f g k t x = 0
  · exact z.ge
  have e := branchSupport z
  rw [branch,if_pos e.2]
  exact div_nonneg (hp.nn x) (branchMarginal hp f g e.1).le

structure JointCuts (B : Finset α) (p : α → ℝ) (f : α → β) (g : α → ℤ)
    (T : Finset ℝ) (u : ℝ → ℝ) (k : β → ℝ → ℤ) : Prop where
  cuts : Cuts T u
  order : ∀ a ∈ support B p f, MonotoneOn (k a) T
  dist : ∀ a ∈ support B p f, push T u (k a) = push B (given B p f a) g

theorem jointCuts (hp : OnSet B p) (f : α → β) (g : α → ℤ) :
    ∃ T u k, JointCuts B p f g T u k := by
  obtain ⟨T,u,k,c,h⟩ := commonQuantile (support B p f) B (given B p f)
    (fun _ ha => givenLaw hp ha) g
  exact ⟨T,u,k,c,fun a ha => (h _ ha).1,fun a ha => (h _ ha).2⟩

theorem branchPush (hp : OnSet B p) (h : JointCuts B p f g T u k) {t : ℝ} (ht : t ∈ T) :
    push B (branch B p f g k t) f = push B p f := by
  funext y
  by_cases hy : y ∈ support B p f
  · let m := push B (given B p f y) g (k y t)
    have pos : 0 < m := by
      unfold m
      rw [← h.dist y hy]
      exact (h.cuts.pos _ ht).trans_le (lePush h.cuts.law (k y) ht)
    have eq (x) (_ : x ∈ B) : (if f x = y then branch B p f g k t x else 0) =
        if g x = k y t then (push B p f y / m) * given B p f y x else 0 := by
      by_cases e : f x = y
      · by_cases d : g x = k y t
        · rw [if_pos e,if_pos d,branch,if_pos (by rw [e,d]),← e]
          rw [← givenWeight hp f x] -- numerator only
          unfold m
          rw [← d,← e]
          ring
        simp [branch,e,d,Ne.symm d]
      simp [e,given]
    change ∑ x ∈ B.filter (fun x => f x = y), branch B p f g k t x = _
    rw [sum_filter,sum_congr rfl eq,← sum_filter,← mul_sum]
    exact div_mul_cancel₀ _ pos.ne'
  rw [(suppLaw hp f).off _ hy]
  apply sum_eq_zero
  intro x hx
  by_contra e
  exact hy ((mem_filter.mp hx).2 ▸ inSupport hp f (branchSupport e).1)

theorem branchLaw (hp : OnSet B p) (h : JointCuts B p f g T u k) {t : ℝ} (ht : t ∈ T) :
    OnSet B (branch B p f g k t) := by
  refine ⟨branchNN hp _ _ _ _,fun x hx => ?_,?_⟩
  · simp [branch,hp.off x hx]
  rw [← pushNorm _ _ f,branchPush hp h ht,pushNorm,hp.norm]

theorem branchMix (hp : OnSet B p) (h : JointCuts B p f g T u k) :
    mix T u (branch B p f g k) = p := by
  funext x
  by_cases z : p x = 0
  · simp [mix,branch,z]
  simp only [mix,branch,mul_ite,mul_zero,← sum_filter,← sum_mul]
  change push T u (k (f x)) (g x) * _ = _
  rw [h.dist _ (inSupport hp f z),mul_div_cancel₀ _ (branchMarginal hp f g z).ne']

end Mass.Info
