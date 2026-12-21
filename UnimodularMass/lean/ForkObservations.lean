import ForkStability
import Partition
/-! The common-offset observation at a fork has three possible states.
The state of the right child is a difference of two rounded values. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
open Info
variable {S : Finset ℝ} {w : ℝ → ℝ}

def frac (u : ℝ) := u - ⌊u⌋

def observe (u v : ℝ) (s : ℝ) := (bump s u,bump s v)

def pairBits (u v : ℝ) (p : ℤ × ℤ) :=
  (p.2-⌊v⌋,p.1-p.2-⌊u-v⌋)

def steps (u v : ℝ) := pairBits u v ∘ observe u v

def delta (u v : ℝ) := ⌊u⌋-⌊v⌋-⌊u-v⌋

def accurate (S : Finset ℝ) (w : ℝ → ℝ) (u : ℝ) :=
  ∑ s ∈ S, w s * (bump s u:ℝ) = u

theorem pairBits_inj (u v : ℝ) : Function.Injective (pairBits u v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [pairBits,Prod.mk.injEq] at *
  omega

theorem outBits (u v : ℝ) (p : ℤ × ℤ) :
    into (delta u v) (pairBits u v p) = p.1 - ⌊u⌋ := by
  simp only [into,pairBits,delta]; ring

theorem stepParent (u v s : ℝ) :
    into (delta u v) (steps u v s) = bump s u - ⌊u⌋ := outBits u v _

theorem nearBit {u : ℝ} {k : ℤ} (h : ⌊u⌋ ≤ k ∧ k ≤ ⌈u⌉) : k - ⌊u⌋ ∈ two := by
  have := Int.ceil_le_floor_add_one u
  rw [bounds]; omega

theorem step_mem (u v : ℝ) {s : ℝ} (h : 0 < s ∧ s ≤ 1) :
    steps u v s ∈ choices (delta u v) := by
  rw [mem_choices,stepParent]
  exact ⟨⟨nearBit (bumpNear h v),nearBit (bumpDiff h u v)⟩,nearBit (bumpNear h u)⟩

theorem stepMean {u v : ℝ} (hw : OnSet S w) (a : accurate S w u)
    (b : accurate S w v) :
    (∑ s ∈ S, w s * ((steps u v s).1:ℝ)) = frac v ∧
    (∑ s ∈ S, w s * ((steps u v s).2:ℝ)) = frac (u-v) ∧
    (∑ s ∈ S, w s * (into (delta u v) (steps u v s):ℝ)) = frac u := by
  simp only [stepParent]
  simp only [steps,Function.comp_apply,pairBits,observe,Int.cast_sub,mul_sub,
    sum_sub_distrib,← sum_mul,hw.norm,one_mul,show ∑ s ∈ S, w s * (bump s u:ℝ) = u from a,
    show ∑ s ∈ S, w s * (bump s v:ℝ) = v from b,frac,and_self]

theorem stepEnt {u v : ℝ} (hw : OnSet S w)
    (hq : OnSet (choices (delta u v)) (push S w (steps u v))) :
    Step.charge S w (observe u v) =
      Hfin (choices (delta u v)) (push S w (steps u v)) -
      H (choices (delta u v)) (push S w (steps u v)) (into (delta u v)) := by
  have a : H S w (observe u v) = H S w (steps u v) :=
    entEqOfPartition hw fun _ _ _ _ _ _ => (pairBits_inj u v).eq_iff.symm
  have b : H S w (Prod.fst ∘ observe u v) = H S w (into (delta u v) ∘ steps u v) := by
    apply entEqOfPartition hw
    intro x _ _ y _ _
    simp only [Function.comp_apply,stepParent,observe,sub_left_inj]
  rw [Step.charge,a,b,entSame (pushVia hw hq rfl (into (delta u v))),
    H,entOn (pushLaw hw (steps u v)).off hq.off]

end Mass.Hierarchy
