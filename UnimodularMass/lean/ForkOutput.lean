import ForkMarginals
/-! A reconstruction step may change the coordinates of the output.
Its leaf words must remain recoverable to preserve entropy. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}
variable {n : κ → ℕ} {j : κ} {q : Finset I → ℝ}
variable {γ : Type} [DecidableEq γ] {C : Finset γ} {Y : γ → I → ℤ} {Q : γ → ℝ}

def Legal (tag : I → κ) (d : κ → ℤ) (z : I → ℝ) (F : Finset (Fork I)) (y : I → ℤ) :=
  (∀ j, read y (byLabel tag j) = d j) ∧
  ∀ A ∈ nodes univ F, ⌊value z A⌋ ≤ read y A ∧ read y A ≤ ⌈value z A⌉

def covers (C : Finset γ) (Y : γ → I → ℤ) (tag : I → κ) (d : κ → ℤ)
    (z : I → ℝ) (F : Finset (Fork I)) :=
  ∀ y, Legal tag d z F y → ∃ x ∈ C, Y x = y

structure Matches (C : Finset γ) (Q : γ → ℝ) (Y : γ → I → ℤ)
    (tag : I → κ) (d : κ → ℤ) (z : I → ℝ) (F : Finset (Fork I)) : Prop where
  law : OnSet C Q
  support : ∀ x ∈ C, Q x ≠ 0 → Legal tag d z F (Y x)
  near : ∀ A ∈ nodes univ F, Near C Q (fun x => read (Y x) A) (value z A)

theorem pushRound {α : Type} {D : Finset α} {p : α → ℝ} {f : α → γ}
    {g : α → ℤ} {l : γ → ℤ} {x : ℝ}
    (hp : OnSet D p) (hQ : OnSet C Q) (e : push D p f = Q)
    (a : Near D p g x) (b : ∀ i ∈ D, p i ≠ 0 → l (f i) = g i) : Near C Q l x := by
  constructor
  · rw [sumLaw hp hQ e (fun v => (l v:ℝ)),← a.mean]
    refine sum_congr rfl fun i hi => ?_
    by_cases n : p i = 0
    · simp [n]
    rw [b i hi n]
  intro y _ hy
  subst Q
  obtain ⟨i,hi,n,rfl⟩ := pushPiece hp ((hQ.nn y).lt_of_ne (Ne.symm hy))
  rw [b i hi n.ne']
  exact a.small i hi n.ne'

theorem matchMask (m : quota tag z d)
    (hq : OnSet (assigned tag z d F) q)
    (e : ∀ i, push (assigned tag z d F) q (fun X => bit X i) = bern z i)
    {f : Finset I → γ}
    (b : ∀ X ∈ assigned tag z d F, q X ≠ 0 → f X ∈ C ∧ Y (f X) = decode z X) :
    Matches C (push (assigned tag z d F) q f) Y tag d z F := by
  have hQ : OnSet C (push (assigned tag z d F) q f) :=
    pushOn hq fun i hi a => (b i hi a).1
  have near (A) (hA : A ∈ nodes univ F) :
      Near C (push (assigned tag z d F) q f) (fun x => read (Y x) A) (value z A) :=
    pushRound hq hQ rfl (nodeNear hq e hA) fun i hi a => congrArg (read · A) (b i hi a).2
  refine ⟨hQ,?_,near⟩
  intro x hx nx
  refine ⟨?_,fun A a => (near A a).small x hx nx⟩
  obtain ⟨i,hi,n,rfl⟩ := pushPiece hq ((hQ.nn x).lt_of_ne (Ne.symm nx))
  rw [(b i hi n.ne').2]
  exact matchQuota m hi

theorem rounded [Nonempty γ] (j : κ) (hn : sized tag n) (hw : Cuts S w) (t : Tree univ F)
    (h : exactOn S w z univ F) (m : quota tag z d) (r : covers C Y tag d z F) :
    ∃ Q, Matches C Q Y tag d z F ∧
      (∀ k ∈ F, push C Q (sample k ∘ Y) = push S w (common z k)) ∧
      budget S w z F - loss n j ≤ Hfin C Q := by
  obtain ⟨q,hq,e,c⟩ := realize j hn hw t h m
  let D := assigned tag z d F
  have all (X) (hX : X ∈ D) (nx : q X ≠ 0) : ∃ x ∈ C, Y x = decode z X :=
    r _ ⟨matchQuota m hX,fun _ a => (nodeNear hq e a).small X hX nx⟩
  choose! f a b using all
  have M := matchMask m hq e (f := f) (Y := Y)
    (fun X hX nx => ⟨a X hX nx,b X hX nx⟩)
  refine ⟨_,M,?_,?_⟩
  · intro k hk
    rw [← pushVia hq M.law rfl (sample k ∘ Y),← keeps hw t h hq e k hk]
    exact pushCongr fun X hX nx => by simp only [Function.comp_apply,b X hX nx]
  have eq : H D q f = Hfin C (push D q f) := entOn (pushLaw hq f).off M.law.off
  rw [← eq,entInjective hq (fun X hx nx A ha na a => decodeInj z
    (((b X hx nx).symm.trans (congrArg Y a)).trans (b A ha na)))]
  exact c

end Mass.Hierarchy
