import DegreeFactor
/-! A degree-zero-safe form of the univariate estimate retaining the
central binomial constant. -/
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits
variable {ι : Type} [Fintype ι] {k : ℕ} {p : ι → ℝ}

theorem sharpReduced {n m : ℕ} {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (eq : (k:ℝ) = n*a + m) (N : ℕ) (ns : n ≤ N) :
    1 ≤ factor N * ((X:ℝ[X])^m * bit a ^ n).coeff k := by
  have le : m ≤ k := by exact_mod_cast
    (show (m:ℝ) ≤ k from by rw [eq]; exact le_add_of_nonneg_left (by positivity))
  have lt : k ≤ n + m := by
    have u : (k:ℝ) ≤ n + (m:ℝ) := by
      rw [eq]
      exact add_le_add_left (mul_le_of_le_one_right (by positivity) a1) _
    exact_mod_cast u
  rw [coeff_X_pow_mul',if_pos le]
  by_cases z : n = 0
  · rw [show k-m = 0 by omega,z,pow_zero,coeff_one_zero,mul_one]
    exact factorOne N
  let i := k-m
  let j := n-i
  have e : i+j = n := by unfold j i; omega
  have pos : 0 < (i:ℝ)+j := by exact_mod_cast show 0 < i+j by omega
  have value : a = i / ((i:ℝ)+j) := by
    apply (eq_div_iff pos.ne').mpr
    have g : (i:ℝ) + j = n := by exact_mod_cast e
    rw [g,show (i:ℝ) = (k:ℝ)-m from Nat.cast_sub le]
    linarith
  rw [value,← e,bitMean i j (by omega)]
  exact (one_le_inv_mul₀ (show 0 < peak N from massPos _ _)).mpr (peakLe i j (by omega))

theorem sharpMean (hp : p ∈ slice ι k) {N : ℕ} (le : Fintype.card ι ≤ N) :
    1 ≤ factor N * (bits p).coeff k := by
  obtain ⟨q,hq,m,mx⟩ := extremal hp
  obtain ⟨_,n,_,e,a,b,h,r⟩ := reduce hq (interiorEqual hq m mx)
  have s : (bits q).coeff k ≤ (bits p).coeff k := m hp
  rw [r] at s
  exact (sharpReduced a b h N (e.trans le)).trans
    (mul_le_mul_of_nonneg_left s (factorPos N).le)

variable {u : ι → ℝ} {c L : ℝ} {P : ℝ[X]}

theorem sharpScalar (hu : ∀ i, 0 ≤ u i) (fact : ∀ x : ℝ, P.eval x = c*∏ i, (x+u i))
    (pos : 0 < L) (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ P.eval x)
    {N : ℕ} (le : Fintype.card ι ≤ N) :
    L ≤ factor N * P.coeff k := by
  obtain ⟨s,hs,hit⟩ := tiltTarget hu pos (c := c) (k := k)
    (fun x hx => (cap x hx).trans_eq (fact x))
  have m := sharpMean hit le
  have hc : ContinuousOn (fun t => L*(bits (tilt u t)).coeff k) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousBits k).comp_continuousOn (tiltContinuous hu))
  have e : L*(bits (tilt u s)).coeff k ≤ P.coeff k := by
    refine ContinuousWithinAt.closure_le (s := Set.Ioo (0:ℝ) 1)
      (by rw [closure_Ioo zero_ne_one]; exact hs)
      ((hc s hs).mono Set.Ioo_subset_Icc_self) continuousWithinAt_const (tiltCoeff hu fact cap)
  calc
    _ ≤ L * (factor N * (bits (tilt u s)).coeff k) := le_mul_of_one_le_right pos.le m
    _ = factor N * (L*(bits (tilt u s)).coeff k) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left e (factorPos N).le
end Mass.Bits
