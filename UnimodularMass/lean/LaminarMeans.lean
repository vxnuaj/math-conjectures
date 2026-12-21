import LaminarModel
/-! The demand-dependent shifts commute with finite expectation. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Laminar
open Hierarchy
variable {n r : ℕ} {A : Mat r n}
variable {I K : Type} [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
variable {tag : I → K} {x : Vec n} {b : Vec r} {y : I → ℤ}
open Info
variable {B : Finset (Vec n)} {p : Vec n → ℝ}

theorem avgMatrix {m : ℕ} (h : meanOutput A B p b) (T : Mat m r) (i : Fin m) :
    Block.mean B p (fun x => (T *ᵥ (A *ᵥ x)) i) = ((T *ᵥ b) i : ℝ) := by
  have e (j) : ∑ x ∈ B, p x * ((A *ᵥ x) j:ℝ) = (b j:ℝ) :=
    (sum_congr rfl fun _ _ => mul_comm _ _).trans (h j)
  simp only [Block.mean,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_left_comm _ (T i j:ℝ),← mul_sum]
  simpa only [mulVec,dotProduct,Int.cast_sum,Int.cast_mul] using
    congrArg (fun k => (T i j:ℝ)*k) (e j)

theorem avgOrient {α : Type} (S : Finset α) (q : α → ℝ) (f : α → ℤ) (d : Bool) :
    Block.mean S q (fun x => orient d (f x)) = orient d (Block.mean S q f) := by
  cases d <;> simp [orient,Block.mean,sum_neg_distrib]

namespace Model
variable (M : Model A tag)
omit [DecidableEq I] [Fintype K]

theorem target (h : meanOutput A B p b) : A *ᵥ (M.back *ᵥ b) = b := by
  funext j
  apply Int.cast_injective (α := ℝ)
  have e := avgMatrix h (A * M.back) j
  simp only [← mulVec_mulVec,M.retract] at e
  rw [← e]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (h j)

theorem observe (x : Vec n) (i : Fin n) :
    x i = (M.back *ᵥ (A *ᵥ x)) i + orient (M.flip i) (read (M.word x) (M.sets i)) :=
  congrFun (M.recover x).symm i

theorem average (h : meanOutput A B p b) (i : Fin n) :
    bary B p i = ((M.back *ᵥ b) i : ℝ) +
      orient (M.flip i) (value (avg B p M.word) (M.sets i)) := by
  rw [← avgMatrix h,← nodeAvg,← avgOrient,Block.mean,Block.mean,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by
    rw [mul_comm (x i:ℝ),M.observe x i,Int.cast_add,mul_add]; rfl

theorem quotas (B : Finset (Vec n)) (p : Vec n → ℝ) :
    quota tag (avg B p M.word) 0 := by
  intro j
  rw [← nodeAvg]
  simp [Block.mean,atNode,M.zero _ j]

end Model
end Mass.Laminar
