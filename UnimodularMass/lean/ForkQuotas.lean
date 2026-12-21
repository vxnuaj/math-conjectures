import ForkCapacity
import AssignmentEntropy
/-! Integral totals for the labels give integral residual demands on
upward indicators, including at negative leaf means. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}
variable {κ : Type} [DecidableEq κ] [Fintype I] [Fintype κ]
  {tag : I → κ} {d : κ → ℤ} {N : ℕ}

def byLabel (tag : I → κ) (j : κ) := univ.filter fun i => tag i = j

def quota (tag : I → κ) (z : I → ℝ) (d : κ → ℤ) :=
  ∀ j, value z (byLabel tag j) = (d j:ℝ)

def residual (tag : I → κ) (z : I → ℝ) (d : κ → ℤ) (j : κ) :=
  (d j - read (fun i => ⌊z i⌋) (byLabel tag j)).toNat

def degree (tag : I → κ) (X : Finset I) (j : κ) := (X.filter fun i => tag i = j).card

def assigned (tag : I → κ) (z : I → ℝ) (d : κ → ℤ) (F : Finset (Fork I)) :=
  (paths z univ F 0).filter fun X => degree tag X = residual tag z d

omit [DecidableEq I] in
theorem totalValue (h : quota tag z d) : value z univ = ((∑ j, d j : ℤ):ℝ) := by
  rw [Int.cast_sum]
  rw [sum_congr rfl (fun j _ => (h j).symm)]
  exact (sum_fiberwise univ tag z).symm

omit [DecidableEq I] [Fintype κ] in
theorem residualVal (h : quota tag z d) (j : κ) :
    (residual tag z d j:ℝ) = ∑ i ∈ byLabel tag j, frac (z i) := by
  have e : ((d j - read (fun i => ⌊z i⌋) (byLabel tag j) : ℤ):ℝ) =
      ∑ i ∈ byLabel tag j, frac (z i) := by
    simp only [frac,Int.cast_sub,read,Int.cast_sum,sum_sub_distrib,← h j,value]
  have ne := sum_nonneg (s := byLabel tag j) (fun i _ => show 0 ≤ frac (z i) from Int.fract_nonneg _)
  have a : 0 ≤ d j - read (fun i => ⌊z i⌋) (byLabel tag j) := by exact_mod_cast e.ge.trans' ne
  rw [residual,← Int.cast_natCast,Int.toNat_of_nonneg a,e]

omit [DecidableEq I] [Fintype κ] in
theorem degreeBound (hd : ∀ j, (byLabel tag j).card ≤ N) (X : Finset I) (j : κ) :
    degree tag X j ≤ N :=
  (card_le_card (filter_subset_filter _ (subset_univ X))).trans (hd j)

omit [DecidableEq I] [Fintype I] in
theorem degreeSum (tag : I → κ) (X : Finset I) : ∑ j, degree tag X j = X.card := by
  simpa [degree] using sum_fiberwise X tag (fun _ => 1 : I → ℕ)

theorem quotaTotal (h : quota tag z d) :
    Stable.total (paths z univ F 0) (degree tag) (∑ j, residual tag z d j) := by
  intro X hX
  rw [degreeSum]
  have a := (mem_paths.mp hX).2.1
  rw [state,read_decode,inter_univ,sub_eq_zero] at a
  have e : ((X.card:ℕ):ℝ) = (∑ j, residual tag z d j : ℕ) := by
    rw [Nat.cast_sum,sum_congr rfl (fun j _ => residualVal h j)]
    unfold byLabel
    rw [sum_fiberwise]
    simp only [frac,sum_sub_distrib]
    have b := congrArg Int.cast (α := ℤ) (β := ℝ) a
    rw [read,Int.cast_add,Int.cast_sum,Int.cast_natCast,totalValue h,Int.floor_intCast] at b
    rw [← show ∑ i, z i = ((∑ j, d j : ℤ):ℝ) from totalValue h] at b
    linarith
  exact_mod_cast e

omit [Fintype κ] in
theorem degreeEq (tag : I → κ) (X : Finset I) (j : κ) :
    degree tag X j = (X ∩ byLabel tag j).card := by
  unfold degree
  congr 1
  ext i
  simp [byLabel]

theorem matchQuota (h : quota tag z d) (hX : X ∈ assigned tag z d F) (j : κ) :
    read (decode z X) (byLabel tag j) = d j := by
  have e := congrFun (mem_filter.mp hX).2 j
  rw [read_decode,← degreeEq,e]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_natCast,residualVal h,← h j]
  simp only [read,Int.cast_sum,frac,sum_sub_distrib,value]
  ring
end Mass.Hierarchy
