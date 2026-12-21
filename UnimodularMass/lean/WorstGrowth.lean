import TripleLoss
noncomputable section
open Real
namespace Mass.Worst
open Triples

theorem strict28 : 0 < gapLog 28 := by
  have h : (27:ℝ) < (9/8:ℝ)^(28:ℕ) := by norm_num
  have u := log_lt_log (by norm_num) h
  rw [log_pow] at u
  have a : log 27 = 3 * log 3 := by convert (log_pow (3:ℝ) 3) using 1 <;> norm_num
  rw [a] at u
  unfold gapLog
  linarith

def lowerRate := log (9/8)/48

theorem lowerPos : 0 < lowerRate := div_pos (log_pos (by norm_num)) (by norm_num)

theorem large (k d : ℕ) (h : 464 ≤ min k d) :
    ∃ t ∈ countLosses k d, min k d * lowerRate ≤ t := by
  let s := min k d / 8
  refine ⟨gapLog s,gapMem (by unfold s; omega) (by unfold s; omega) (by unfold s; omega),?_⟩
  have a : (min k d:ℕ) + 16*28 ≤ 16*s := by unfold s; omega
  have g : ((min k d:ℕ):ℝ) + 16*(28:ℝ) ≤ 16*(s:ℝ) := by exact_mod_cast a
  have b := strict28
  unfold gapLog at *
  unfold lowerRate
  push_cast at b
  linarith only [b,mul_le_mul_of_nonneg_right g (log_pos (by norm_num : (1:ℝ) < 9/8)).le]

theorem twoSided (k d : ℕ) (h : 464 ≤ min k d) {S : Set ℝ}
    (sub : countLosses k d ⊆ S) (le : ∀ t ∈ S, t ≤ min k d * rate) :
    min k d * lowerRate ≤ sSup S ∧ sSup S ≤ min k d * rate := by
  obtain ⟨t,mem,lb⟩ := large k d h
  exact ⟨lb.trans (le_csSup ⟨_,fun y hy => le y hy⟩ (sub mem)),csSup_le ⟨t,sub mem⟩ le⟩

/-- Uniform two-parameter growth, including every imbalance between rank and dimension.
Both order choices use the very same lower-bound example. -/
theorem growth : 0 < lowerRate ∧ 0 < rate ∧ ∀ k d : ℕ, 464 ≤ min k d →
    (min k d * lowerRate ≤ sSup (countLosses k d) ∧
      sSup (countLosses k d) ≤ min k d * rate) ∧
    ∀ order : Prop, min k d * lowerRate ≤ sSup (entropyLosses order k d) ∧
      sSup (entropyLosses order k d) ≤ min k d * rate :=
  ⟨lowerPos,ratePos,fun k d h =>
    ⟨twoSided k d h (Set.Subset.refl _) (fun _ e => upper False k d (embed False k d e)),
    fun order => twoSided k d h (embed order k d) (fun _ => upper order k d)⟩⟩
end Mass.Worst

namespace Mass.Triples
open Finset Matrix Worst

/-- The family in the manuscript, simultaneously in the binary cube and
nonnegative standard form, with both dimensions and the exact ratio. -/
theorem binaryFamily (s : ℕ) (hs : 0 < s) :
    (A s).IsTotallyUnimodular ∧ (liftA (A s)).rank = 6*s+1 ∧
    b s 0 1 + b s 0 2 + b s 3 3 = (3:ℤ) • b s 1 2 ∧
    centralDim (A s) 0 1 (b s 1 2) = 2*s+2 ∧
    intervalDim (A s) (fun _ => Set.Ici 0) (b s 1 2) = 2*s+2 ∧
    (∀ d t, Nat.card {x : Vec (width s) // 0 ≤ x ∧ A s *ᵥ x = b s d t} =
      (fiber (A s) (Icc 0 1) (b s d t)).card) ∧
    (fiber (A s) (Icc 0 1) (b s 0 1)).card = 3^s ∧
    (fiber (A s) (Icc 0 1) (b s 0 2)).card = 3^s ∧
    (fiber (A s) (Icc 0 1) (b s 3 3)).card = 1 ∧
    (fiber (A s) (Icc 0 1) (b s 1 2)).card = 3*2^s ∧
    exp ((logN (A s) 0 1 (b s 0 1) + logN (A s) 0 1 (b s 0 2) +
      logN (A s) 0 1 (b s 3 3))/3) / (fiber (A s) (Icc 0 1) (b s 1 2)).card =
      (9/8:ℝ)^((s:ℝ)/3) / 3 :=
  ⟨binaryTU s,tripleRank s,affine s,(geometry s).1,(geometry s).2,
    fun _ _ => (sameCounts hs _ _).1.trans (sameCounts hs _ _).2.symm,
    (sameCounts hs _ _).2.trans (leftCount hs),(sameCounts hs _ _).2.trans (middleCount hs),
    (sameCounts hs _ _).2.trans (rightCount hs),(sameCounts hs _ _).2.trans (centerCount hs),
    exactRatio hs⟩

end Mass.Triples
