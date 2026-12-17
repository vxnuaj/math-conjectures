import Graffiti.Factors
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace GraffitiCounterexample

def Premise (H : Type*) [Group H] : Prop :=
  (Nat.card ↥(Subgroup.center H) : ℝ) / 4 +
      (3 / 4 : ℝ) *
        Real.sqrt ((Nat.card ↥(Subgroup.center H) : ℝ) * (Nat.card H : ℝ))
    ≤ (Nat.card (ConjClasses H) : ℝ)

def Counterexample : Prop :=
  Nat.card G = 360 ∧
    Nat.card ↥(Subgroup.center G) = 1 ∧
    Nat.card (ConjClasses G) = 15 ∧
    Premise G ∧ ¬ IsSolvable G

theorem nonsolvable (H : Type*) [Group H] : ¬ IsSolvable (A5 × H) := by
  intro h
  haveI : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hs : IsSolvable A5 := solvable_of_surjective (f := MonoidHom.fst A5 H)
    (fun a => ⟨(a,1), rfl⟩)
  have hc : IsMulCommutative A5 :=
    isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
  have := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  simp at this

theorem center (H : Type*) [Group H] (hc : Subgroup.center H = ⊥) :
    Nat.card ↥(Subgroup.center (A5 × H)) = 1 := by
  rw [Subgroup.center_prod, hc, alternatingGroup.center_eq_bot (by simp),
    Subgroup.bot_prod_bot]
  exact Nat.card_unique

theorem classes (H : Type*) [Group H] [Finite H] :
    Nat.card (ConjClasses (A5 × H)) = 5 * Nat.card (ConjClasses H) := by
  have h := commProb_prod A5 H
  rw [commProb_def', commProb_def', commProb_def', classesA, Nat.card_prod,
    Nat.cast_mul, div_mul_div_comm] at h
  have hn : (Nat.card A5 : ℚ) * Nat.card H ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Finite.card_pos.ne') (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  exact_mod_cast (div_left_inj' hn).mp h

theorem counterexample : Counterexample := by
  have ho : Nat.card G = 360 := by rw [Nat.card_prod, orderA, orderS]
  have hz : Nat.card ↥(Subgroup.center G) = 1 := center S3 centerS
  have hk : Nat.card (ConjClasses G) = 15 := by rw [classes, classesS]
  refine ⟨ho, hz, hk, ?_, nonsolvable S3⟩
  unfold Premise
  rw [ho, hz, hk]
  norm_num
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 360 by norm_num)]

theorem negation : ¬ ∀ (H : Type) [Group H] [Finite H], Premise H → IsSolvable H :=
  fun h => counterexample.2.2.2.2 (h G counterexample.2.2.2.1)

abbrev Family (m : ℕ) := A5 × DihedralGroup m

theorem family (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) :
    Nat.card (Family m) = 120 * m ∧
    Nat.card ↥(Subgroup.center (Family m)) = 1 ∧
    2 * Nat.card (ConjClasses (Family m)) = 5 * (m+3) ∧
    Premise (Family m) ∧ ¬ IsSolvable (Family m) := by
  haveI : NeZero m := ⟨by omega⟩
  have hn : Nat.card (Family m) = 120 * m := by
    rw [Nat.card_prod, orderA, DihedralGroup.nat_card]
    omega
  have hz := center _ (DihedralGroup.center_eq_bot_of_odd_ne_one ho (by omega))
  have hk : 2 * Nat.card (ConjClasses (Family m)) = 5 * (m+3) := by
    rw [classes, DihedralGroup.card_conjClasses_odd ho]
    obtain ⟨a, ha⟩ := ho
    omega
  refine ⟨hn, hz, hk, ?_, nonsolvable _⟩
  unfold Premise
  rw [hn, hz]
  push_cast
  rw [one_mul]
  have hk' : 2 * (Nat.card (ConjClasses (Family m)) : ℝ) = 5 * (m+3 : ℝ) := by exact_mod_cast hk
  have hp : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hs : 3 * Real.sqrt (120 * (m:ℝ)) < 10 * m + 29 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 120 * m by positivity),
      sq_nonneg (10 * (m:ℝ) - 25)]
  linarith

/-- A uniform sufficient cutoff, including negative coefficients. -/
theorem arbitrary_coefficients (a b : ℝ) : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m →
    a * (Nat.card ↥(Subgroup.center (Family m)) : ℝ) +
      b * Real.sqrt ((Nat.card ↥(Subgroup.center (Family m)) : ℝ) * Nat.card (Family m))
      < Nat.card (ConjClasses (Family m)) ∧ ¬ IsSolvable (Family m) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (a + 30 * b ^ 2)
  refine ⟨N+3, fun m hm ho => ?_⟩
  obtain ⟨hn,hz,hk,_,hs⟩ := family m (by omega) ho
  refine ⟨?_, hs⟩
  rw [hz, hn]
  push_cast
  rw [one_mul, mul_one]
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
  have hk' : 2 * (Nat.card (ConjClasses (Family m)) : ℝ) = 5 * (m+3 : ℝ) := by exact_mod_cast hk
  have hsq := Real.sq_sqrt (show 0 ≤ 120 * (m : ℝ) by positivity)
  nlinarith [sq_nonneg (60 * b - Real.sqrt (120 * (m : ℝ))), Nat.cast_nonneg (α := ℝ) m]

end GraffitiCounterexample
