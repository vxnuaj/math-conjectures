import TiltRange
noncomputable section
open Finset Real Polynomial
open scoped Polynomial
namespace Mass.Bits
variable {ι : Type} [Fintype ι] {k : ℕ} {u : ι → ℝ} {c L : ℝ}

theorem coeffDilate (P : ℝ[X]) (x : ℝ) (j : ℕ) :
    (P.comp (C x*X)).coeff j = P.coeff j * x^j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n; rfl
    · rw [zero_mul]

theorem bitsNonneg {p : ι → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    0 ≤ (bits p).coeff k := by
  classical
  suffices h : ∀ S : Finset ι, ∀ j, 0 ≤ (∏ i ∈ S, bit (p i)).coeff j from h univ k
  intro S
  induction S using Finset.induction_on with
  | empty => intro j; simp [coeff_one]; split <;> norm_num
  | @insert i S hi ih =>
    intro j
    rw [prod_insert hi,bitForm,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
    refine add_nonneg (mul_nonneg (hp i).1 ?_) (mul_nonneg (sub_nonneg.mpr (hp i).2) (ih j))
    cases j with
    | zero => rw [coeff_X_mul_zero]
    | succ j => rw [coeff_X_mul]; exact ih j

variable {P : ℝ[X]}

theorem tiltCoeff (hu : ∀ i, 0 ≤ u i) (factor : ∀ x : ℝ, P.eval x = c*∏ i, (x+u i))
    (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ P.eval x) (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    L*(bits (tilt u s)).coeff k ≤ P.coeff k := by
  let x := s/(1-s)
  have hx : 0 < x := div_pos hs.1 (sub_pos.mpr hs.2)
  have den (i : ι) : 0 < x + u i := add_pos_of_pos_of_nonneg hx (hu i)
  have ti (i : ι) : tilt u s i = x/(x+u i) := by
    unfold tilt
    split
    next e => rw [e,add_zero,div_self hx.ne']
    next h =>
      rw [div_eq_div_iff (tiltDen hu (Set.Ioo_subset_Icc_self hs) i h).ne' (den i).ne']
      have w : 0 < 1-s := sub_pos.mpr hs.2
      unfold x
      field_simp
  have b := bitsNonneg (p := tilt u s) (fun i => by
    rw [ti]; exact ⟨div_nonneg hx.le (den i).le,(div_le_one (den i)).mpr
      (le_add_of_nonneg_right (hu i))⟩) k
  have e : P.comp (C x*X) = C (P.eval x)*bits (tilt u s) := by
    apply Polynomial.funext
    intro r
    rw [eval_comp,eval_mul,eval_C,eval_X,factor,eval_mul,eval_C,factor,
      bits,eval_prod,mul_assoc,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [bitValue,ti]
    have h := den i
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hx k)
  rw [← coeffDilate,e,coeff_C_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (cap x hx) b

/-- The uniform capacity loss for any real polynomial whose roots are all nonpositive.
The positive upper bound on the degree may strictly exceed it. -/
theorem scalarCapacity (hu : ∀ i, 0 ≤ u i) (factor : ∀ x : ℝ, P.eval x = c*∏ i, (x+u i))
    (pos : 0 < L) (cap : ∀ x : ℝ, 0 < x → L*x^k ≤ P.eval x)
    {N : ℕ} (hn : 0 < N) (le : Fintype.card ι ≤ N) :
    L ≤ √(2*N) * P.coeff k := by
  obtain ⟨s,hs,hit⟩ := tiltTarget hu pos (c := c) (k := k)
    (fun x hx => (cap x hx).trans_eq (factor x))
  have m := meanAtom hit hn le
  have hc : ContinuousOn (fun t => L*(bits (tilt u t)).coeff k) (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousBits k).comp_continuousOn (tiltContinuous hu))
  have e : L*(bits (tilt u s)).coeff k ≤ P.coeff k := by
    refine ContinuousWithinAt.closure_le (s := Set.Ioo (0:ℝ) 1)
      (by rw [closure_Ioo zero_ne_one]; exact hs)
      ((hc s hs).mono Set.Ioo_subset_Icc_self) continuousWithinAt_const (tiltCoeff hu factor cap)
  calc
    _ ≤ L * (√(2*N) * (bits (tilt u s)).coeff k) := le_mul_of_one_le_right pos.le m
    _ = √(2*N) * (L*(bits (tilt u s)).coeff k) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left e (sqrt_nonneg _)
end Mass.Bits
