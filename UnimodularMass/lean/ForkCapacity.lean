import ForkEntropy

/-! A variational lower bound on a positive subtree partition function. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}

def price (S : Finset ℝ) (w : ℝ → ℝ) (z : I → ℝ) (e : Fork I) :=
  Step.charge S w (observe (value z (e.1 ∪ e.2)) (value z e.1))

def budget (S : Finset ℝ) (w : ℝ → ℝ) (z : I → ℝ) (F : Finset (Fork I)) :=
  ∑ e ∈ F, price S w z e

def exactOn (S : Finset ℝ) (w : ℝ → ℝ) (z : I → ℝ)
    (U : Finset I) (F : Finset (Fork I)) :=
  ∀ A ∈ nodes U F, accurate S w (value z A)

theorem budgetBound (hw : Cuts S w) (t : Tree U F) (h : exactOn S w z U F)
    {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    budget S w z F + (∑ i ∈ U, frac (z i) * log (x i)) ≤
      blend (value z U) (eval z U F x) := by
  induction t with
  | leaf i =>
    simp [budget,value,blend,(evalLeaf z i x).1,(evalLeaf z i x).2]
  | @branch U V F G l r d ih jh =>
    have hp := h _ (root _ _)
    rw [exactOn,branchNodes] at h
    have h₁ : exactOn S w z U F := fun _ a => h _ (mem_insert_of_mem (mem_union_left _ a))
    have h₂ : exactOn S w z V G := fun _ a => h _ (mem_insert_of_mem (mem_union_right _ a))
    have g := forkBound hw hp (h₁ _ (root _ _)) (positive l z hx) (positive r z hx)
    have e : value z (U ∪ V) - value z U = value z V := by rw [value_union d,add_sub_cancel_left]
    have k : delta (value z (U ∪ V)) (value z U) = carry z U V := by rw [delta,e]; rfl
    rw [k,e] at g
    rw [budget,l.joinSum r d,sum_union d,evalJoin l r d]
    have a := ih h₁
    have b := jh h₂
    unfold budget at a b
    rw [price]
    dsimp only
    linarith only [a,b,g]

theorem lower (hw : Cuts S w) (t : Tree U F) (h : exactOn S w z U F)
    (m : value z U = (b:ℝ)) {x : I → ℝ} (hx : ∀ i, 0 < x i) :
    budget S w z F + (∑ i ∈ U, frac (z i) * log (x i)) ≤ log (eval z U F x 0) := by
  have a := budgetBound hw t h hx
  simpa only [blend,m,frac,Int.floor_intCast,sub_self,sub_zero,one_mul,zero_mul,add_zero] using a

end Mass.Hierarchy
