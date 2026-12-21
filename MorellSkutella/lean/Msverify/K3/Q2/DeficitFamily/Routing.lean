/- Explicit successful path selections in every member of the family. -/
import Msverify.K3.Q2.DeficitFamily.Deficit

namespace Msverify.K3.Q2.DeficitFamily
open JointFractional Foundation

def localP : Fin 3 → Fin 17 → ℤ :=
  ![![1,0,1,0,1,0,0,0,1,0,0,0,1,0,0,0,1],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,0,1,1,0,0,1,1,0,0,1,1,0,1]]

def outerP : Fin 3 → Fin 5 → ℤ := ![![1,0,0,0,0],![0,0,0,0,1],![0,0,1,0,0]]

variable (n : ℕ)
def P (i : Fin 3) := join n (localP i) (outerP i)

set_option maxHeartbeats 3000000 in
theorem paths :
    ∃ p : Msverify.Routing (tail n) (head n) 0 (t n),
      ∀ i a, (p i).flow a = P n i a := by
  have hf : ∀ i z, div left right (localP i) z = endpointBalance 0 10 (![1,0,1] i) z := by
    decide +kernel
  have hg : ∀ i z, div start finish (outerP i) z =
      endpointBalance 0 (goal i) 1 z - endpointBalance 0 1 (![1,0,1] i) z := by
    decide +kernel
  have hn (i : Fin 3) (a : Arc n) : 0 ≤ P n i a := by
    rcases a with ⟨_,j⟩|e
    · exact (show ∀ i j, 0 ≤ localP i j by decide) i j
    · exact (show ∀ i e, 0 ≤ outerP i e by decide) i e
  have h (i : Fin 3) := exists_directedPath_eq_integerUnitFlow (tail n) (head n)
    (away n i) (ranked n) (P n i) (hn i) (balance n _ _ i _ 1 (hf i) (hg i))
  choose p hp using h
  exact ⟨p,fun i a => (hp i a).symm⟩

def check (x h a b c : ℤ) : Bool :=
  decide ((if 200 < h then (1:ℤ) else 0) ≤ a+b+c ∧
    (x < 1000 → a+b+c ≤ 1) ∧ a+b ≤ 1 ∧
    |200 * (9*a+9*b+5*c) - x| ≤ 1800)

theorem checks (a : Arc n) : check (mass n a) (count n a) (P n 0 a) (P n 1 a) (P n 2 a) := by
  rcases a with ⟨_,j⟩|e
  · exact (show ∀ j, check (9*block 0 j + 9*block 1 j + 5*block 2 j)
      (block 0 j + block 1 j + block 2 j) (localP 0 j) (localP 1 j) (localP 2 j) by decide +kernel) j
  · exact (show ∀ e, check (9*ends 0 e + 9*ends 1 e + 5*ends 2 e)
      (ends 0 e + ends 1 e + ends 2 e) (outerP 0 e) (outerP 1 e) (outerP 2 e) by decide +kernel) e

theorem succeeds :
    ∃ p : Msverify.Routing (tail n) (head n) 0 (t n),
      PathFeasible (tail n) (head n) 0 (t n) (X n).Thin (X n).Mid (X n).undiscountedLower p ∧
      FinalGood (tail n) (head n) (X n) p := by
  obtain ⟨p,hp⟩ := paths n
  have H (a) := of_decide_eq_true (checks n a)
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · intro a
    rw [lower_eq,hp,hp,hp]
    exact (H a).1
  · intro a ha
    rw [hp,hp,hp]
    apply (H a).2.1
    change (X n).aggregate a < 5 at ha
    rw [aggregate] at ha
    have h : (mass n a : ℝ) < 1000 := by linarith
    exact_mod_cast h
  · intro a _
    rw [hp,hp]
    exact (H a).2.2.1
  · intro a
    change |routingLoad (tail n) (head n) (K n).demand p a - (X n).aggregate a| ≤ 9
    rw [aggregate,routingLoad,Fin.sum_univ_three,hp,hp,hp]
    change |9 * (P n 0 a : ℝ) + 9 * P n 1 a + 5 * P n 2 a - (mass n a : ℝ) / 200| ≤ 9
    have h : |200 * (9 * (P n 0 a : ℝ) + 9 * P n 1 a + 5 * P n 2 a) - mass n a| ≤ 1800 :=
      by exact_mod_cast (H a).2.2.2
    rw [abs_le] at h ⊢
    constructor <;> linarith

theorem witness :
    Function.Injective (t n) ∧
    C1.EquationOne (tail n) (head n) 0 (t n) (K n).demand (X n).aggregate ∧
    MQOne (K n) ∧ (K n).OpenRegime ∧
    (∀ a, 0 < (X n).aggregate a ∧ (X n).aggregate a < (K n).d2) ∧
    FiniteCap (X n) (S n) ∧ baselineDeficit (X n) (S n) = (n : ℤ) ∧
    (∃ p : Msverify.Routing (tail n) (head n) 0 (t n),
      CarrierPathFeasible (X n) (p 2) (pathLoad p) ∧ FinalGood (tail n) (head n) (X n) p) ∧
    C1.Good (tail n) (head n) 0 (t n) (K n).demand (X n).aggregate := by
  obtain ⟨p,hp,hgood⟩ := succeeds n
  refine ⟨distinct n, (C1.equationOne_iff (distinct n) (away n)).mpr ((X n).isFractional _ _),
    (regime n).1,(regime n).2,supported n,finite n _,deficit n,
    ⟨p,(carrierPath_iff_triple (X n) (unit_q n) _ _).mpr ⟨p,rfl,rfl,hp⟩,hgood⟩, p, ?_⟩
  have hs : Antitone (K n).demand := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    fin_cases i
    · exact (K n).demand_order₁₂
    · exact (K n).demand_order₂₃
  intro a
  rw [C1.largest_eq_of_sorted hs]
  have hv : |routingLoad (tail n) (head n) (K n).demand p a - (X n).aggregate a| ≤
      (K n).demand 0 := hgood a
  rw [abs_le] at hv
  constructor <;> linarith


end Msverify.K3.Q2.DeficitFamily
