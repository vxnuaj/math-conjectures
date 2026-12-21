/- Actual commodity data on the repeated graph. -/
import Msverify.K3.Q2.DeficitFamily.Graph

namespace Msverify.K3.Q2.DeficitFamily
open Foundation JointFractional LowLowerSlack

def block (i : Fin 3) (j : Fin 17) : ℤ := (![13,13,25] i) * sizes j
def ends : Fin 3 → Fin 5 → ℤ :=
  ![![104,0,0,96,0],![0,104,0,0,96],![0,0,200,0,0]]

def U (n : ℕ) (i : Fin 3) := join n (block i) (ends i)

set_option maxHeartbeats 3000000 in
theorem balanced (n : ℕ) (i : Fin 3) (v : Node n) :
    div (tail n) (head n) (U n i) v = endpointBalance 0 (t n i) 200 v := by
  have hf : ∀ i z, div left right (block i) z = endpointBalance 0 10 (![104,104,200] i) z := by
    decide +kernel
  have hg : ∀ i z, div start finish (ends i) z =
      endpointBalance 0 (goal i) 200 z - endpointBalance 0 1 (![104,104,200] i) z := by
    decide +kernel
  exact balance n _ _ i _ 200 (hf i) (hg i) v

theorem nonneg (n : ℕ) (i : Fin 3) (a : Arc n) : 0 ≤ U n i a := by
  rcases a with ⟨j,k⟩|e
  · exact (show ∀ i k, 0 ≤ block i k by decide) i k
  · exact (show ∀ i e, 0 ≤ ends i e by decide) i e

noncomputable section
variable (n : ℕ)

def K : K3Instance (tail n) (head n) where
  source := 0
  terminal := t n
  demand := ![9,9,5]
  dag := ranked n
  terminal_ne_source := away n
  demand_pos := by intro i; fin_cases i <;> norm_num
  demand_order₁₂ := (show (9 : ℝ) ≤ 9 by norm_num)
  demand_order₂₃ := (show (5 : ℝ) ≤ 9 by norm_num)

theorem unit_m : (K n).m = 1 := by
  change ⌊(9 : ℝ) / 5⌋ = 1
  rw [Int.floor_eq_iff]; norm_num

theorem unit_c : (K n).c = 5 := by
  rw [K3Instance.c,K3Instance.e2,unit_m,Int.cast_one,one_mul]
  rfl

theorem unit_q : (K n).q = 1 := by
  change ⌊(9 : ℝ) / (K n).c⌋ = 1
  rw [unit_c,Int.floor_eq_iff]; norm_num

theorem regime : MQOne (K n) ∧ (K n).OpenRegime := by
  refine ⟨⟨unit_m n,unit_q n⟩,?_⟩
  change 0 < (9 : ℝ) - (K n).c
  rw [unit_c]; norm_num

def X : K3FractionalFlow (tail n) (head n) (K n) where
  commodity i a := ((K n).demand i / 200) * U n i a
  nonneg i a := mul_nonneg (div_nonneg ((K n).demand_pos i).le (by norm_num))
    (by exact_mod_cast nonneg n i a)
  divergence i v := by
    rw [div_const_mul,div_intCast,balanced]
    change _ = realEndpointBalance 0 (t n i) ((K n).demand i) v
    simp only [endpointBalance,realEndpointBalance]
    split_ifs <;> push_cast <;> ring

theorem normalized (i : Fin 3) (a : Arc n) :
    (X n).normalized i a = (U n i a : ℝ) / 200 := by
  change ((K n).demand i / 200) * U n i a / (K n).demand i = _
  field_simp [((K n).demand_pos i).ne']

def mass (a : Arc n) : ℤ := 9 * U n 0 a + 9 * U n 1 a + 5 * U n 2 a
def count (a : Arc n) : ℤ := U n 0 a + U n 1 a + U n 2 a

theorem aggregate (a : Arc n) : (X n).aggregate a = (mass n a : ℝ) / 200 := by
  rw [K3FractionalFlow.aggregate,Fin.sum_univ_three]
  change (9/200 : ℝ)*U n 0 a + 9/200*U n 1 a + 5/200*U n 2 a = _
  unfold mass
  push_cast
  ring

theorem mass_range (a : Arc n) : 0 < mass n a ∧ mass n a < 1800 := by
  rcases a with ⟨i,j⟩|e
  · exact (show ∀ j, let x := 9*block 0 j + 9*block 1 j + 5*block 2 j; 0 < x ∧ x < 1800 by decide +kernel) j
  · exact (show ∀ e, let x := 9*ends 0 e + 9*ends 1 e + 5*ends 2 e; 0 < x ∧ x < 1800 by decide +kernel) e

theorem supported (a : Arc n) : 0 < (X n).aggregate a ∧ (X n).aggregate a < (K n).d2 := by
  rw [aggregate]
  have h : (K n).d2 = 9 := rfl
  have r : (0 : ℝ) < mass n a ∧ (mass n a : ℝ) < 1800 := by exact_mod_cast mass_range n a
  rw [h]
  constructor <;> linarith

theorem finite (S : Finset (Node n)) : FiniteCap (X n) S :=
  (finiteCap_iff_no_fat_exit (X n) S).mpr fun a _ => (supported n a).2

theorem low (a : Arc n) : (X n).undiscountedLower a ≤ 1 := by
  by_cases ht : (X n).Thin a
  · have h' := ((X n).windows.thin_lower_zero a ht)
    omega
  · exact (X n).undiscountedLower_le_one_of_mid
      ((X n).pathDecomposition _ _) a ⟨le_of_not_gt ht,(supported n a).2⟩

theorem lower_eq (a : Arc n) :
    (X n).undiscountedLower a = if 200 < count n a then 1 else 0 := by
  have ht := graph_lower_zero_iff_normalized_total_le_one (X n) (unit_m n) (unit_q n) a
  rw [normalized,normalized,normalized,← add_div,← add_div,div_le_iff₀ (by norm_num : (0:ℝ) < 200),
      one_mul] at ht
  have hc : (X n).undiscountedLower a = 0 ↔ count n a ≤ 200 := by
    unfold count
    exact_mod_cast ht
  have hl := low n a
  have hn := (X n).undiscountedLower_nonneg a
  split <;> omega

end
end Msverify.K3.Q2.DeficitFamily
