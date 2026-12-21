import RoundMix
noncomputable section
open Finset Real
namespace Mass.Block
open Info
variable {α β I J : Type} [DecidableEq β] {B : Finset α} {f : α → β}
  {p : α → ℝ} {μ : β → ℝ} {S : Finset ℝ} {w : ℝ → ℝ}
  {g : J → I → α → ℤ}

def mean (B : Finset α) (p : α → ℝ) (a : α → ℤ) := ∑ x ∈ B, p x * (a x:ℝ)

def cond (B : Finset α) (p : α → ℝ) (f : α → β) := Hfin B p - H B p f

structure Valid (B : Finset α) (p : α → ℝ) (f : α → β) (μ : β → ℝ) : Prop where
  law : OnSet B p
  demand : push B p f = μ

structure Offsets (B : Finset α) (f : α → β) (μ : β → ℝ)
    (g : J → I → α → ℤ) (S : Finset ℝ) (w : ℝ → ℝ) : Prop where
  cuts : Cuts S w
  exactMean : ∀ {p}, Valid B p f μ → ∀ j i, fixed p f (g j i) →
    ∑ s ∈ S, w s * (bump s (mean B p (g j i)):ℝ) = mean B p (g j i)

theorem possible (B : Finset α) (f : α → β) (μ : β → ℝ) (a : α → ℤ) :
    ∃ C : Finset ℝ, ∀ p, Valid B p f μ → fixed p f a → mean B p a ∈ C := by
  classical
  let A := B.image f
  let W (x : A → α) := ∑ y : A, μ y * (a (x y):ℝ)
  refine ⟨(Fintype.piFinset (fun _ : A => B)).image W,?_⟩
  intro p hp d
  have ex (y : A) : ∃ x ∈ B, ∀ z, p z ≠ 0 → f z = y.val → a x = a z := by
    by_cases e : ∃ x, p x ≠ 0 ∧ f x = y.val
    · obtain ⟨x,hx,h⟩ := e
      exact ⟨x,Classical.byContradiction fun b => hx (hp.law.off _ b),
        fun z hz hz' => d x hx z hz (h.trans hz'.symm)⟩
    obtain ⟨x,hx,_⟩ := mem_image.mp y.property
    exact ⟨x,hx,fun z hz hz' => False.elim (e ⟨z,hz,hz'⟩)⟩
  choose x hx eq using ex
  let r (y : β) := if h : y ∈ A then (a (x ⟨y,h⟩):ℝ) else 0
  refine mem_image.mpr ⟨x,Fintype.mem_piFinset.mpr hx,?_⟩
  have wv : W x = ∑ y ∈ A, μ y*r y := by
    rw [← sum_attach]
    exact sum_congr rfl fun y _ => by rw [show r y = _ from dif_pos y.property]
  rw [wv,← hp.demand,show A = B.image f by rfl,Info.expect,mean]
  apply sum_congr rfl
  intro z hz
  by_cases nz : p z = 0
  · simp [nz]
  have hy : f z ∈ A := mem_image_of_mem _ hz
  rw [show r (f z) = _ from dif_pos hy,eq ⟨f z,hy⟩ z nz rfl]

theorem offsets [Fintype J] [Fintype I] (B : Finset α) (f : α → β) (μ : β → ℝ)
    (g : J → I → α → ℤ) : ∃ S w, Offsets B f μ g S w := by
  choose C h using fun j i => possible B f μ (g j i)
  obtain ⟨S,w,c,e⟩ := bumpLaw (univ.biUnion fun j => univ.biUnion (C j))
  exact ⟨S,w,c,fun {p} hp j i d => e _ (mem_biUnion.mpr ⟨j,mem_univ _,
    mem_biUnion.mpr ⟨i,mem_univ _,h j i p hp d⟩⟩)⟩

variable {T : Finset ℝ} {u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ}

theorem validBranch (hp : Valid B p f μ) (h : JointCuts B p f a T u k)
    {t : ℝ} (ht : t ∈ T) : Valid B (branch B p f a k t) f μ :=
  ⟨branchLaw hp.law h ht,(branchPush hp.law h ht).trans hp.demand⟩

theorem split (hp : OnSet B p) (h : JointCuts B p f a T u k) :
    cond B p f = (∑ t ∈ T, u t * cond B (branch B p f a k t) f) +
      ∑ y ∈ support B p f, push B p f y * H T u (k y) := by
  have e (t) (ht : t ∈ T) :
      u t * cond B (branch B p f a k t) f =
      u t * Hfin B (branch B p f a k t) - u t * H B p f := by
    rw [cond,entSame (branchPush hp h ht),mul_sub]
  rw [cond,sum_congr rfl e,sum_sub_distrib,← sum_mul,h.cuts.law.norm,one_mul,branchEntropy hp h]
  ring

theorem defined (_hp : OnSet B p) (d : fixed p f id) : cond B p f = 0 := by
  rw [cond,entAsSum,Hfin,sub_eq_zero]
  apply sum_congr rfl
  intro x hx
  by_cases e : p x = 0
  · simp [e]
  have v : push B p f (f x) = p x := by
    refine sum_eq_single_of_mem x (mem_filter.mpr ⟨hx,rfl⟩) (fun y hy ne => ?_)
    by_contra nz
    exact ne (d y nz x e (mem_filter.mp hy).2)
  rw [v]
end Mass.Block
