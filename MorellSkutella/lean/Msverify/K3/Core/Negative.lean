/- Negative discounted entries in the original single-cap inequality. -/
import Msverify.K3.Core.SingleCap
import Msverify.Foundations.Certificates

namespace Msverify.K3.Negative

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2))

noncomputable def penalty (e : A) : ℝ :=
  max 0 (-(X.discountedLoad P e + I.rho2 * X.normalized 1 e))

theorem limit (e : A) :
    penalty X P e ≤ (if X.discountedLoad P e < 0 then I.e3 else 0) ∧
    (if X.discountedLoad P e < 0 then (1 : ℤ) else 0) ≤ P.flow e := by
  have hx : 0 ≤ X.roundedAggregate e :=
    add_nonneg (add_nonneg
      (mul_nonneg I.e1_pos.le (X.normalized_nonneg 0 e))
      (mul_nonneg I.e2_pos.le (X.normalized_nonneg 1 e))) (X.nonneg 2 e)
  have h := mul_nonneg I.rho2_nonneg (X.normalized_nonneg 1 e)
  unfold penalty
  split_ifs with hn
  · have hp : P.flow e = 1 := by
      rcases P.flow_eq_zero_or_one e with h0|h1
      · rw [K3FractionalFlow.discountedLoad,h0,Int.cast_zero,mul_zero,sub_zero] at hn
        exact (not_lt.mpr hx hn).elim
      exact h1
    rw [K3FractionalFlow.discountedLoad,hp,Int.cast_one]
    exact ⟨max_le I.d3_pos.le (by linarith),le_rfl⟩
  · exact ⟨max_le le_rfl (by linarith),P.flow_nonneg e⟩

noncomputable def corrected (e : A) : ℝ :=
  X.discountedLoad P e + I.rho2 * X.normalized 1 e + penalty X P e

theorem point (e : A) :
    I.c * X.discountedLower P e ≤ corrected X P e ∧
    (X.discountedLower P e ≠ 0 → I.c * X.discountedLower P e < corrected X P e) := by
  unfold corrected penalty
  by_cases he : X.discountedLower P e = 0
  · rw [he,Int.cast_zero,mul_zero]
    exact ⟨by linarith [le_max_right (0:ℝ) (-(X.discountedLoad P e + I.rho2 * X.normalized 1 e))],
      fun hn => (hn rfl).elim⟩
  have ht := (discountedLower_pointwise_augmented X (X.pathDecomposition _ _) P e).2 he
  rw [if_neg he] at ht
  have h := (X.windows.lower_bounds e).2.1
  have hu := le_max_left (0:ℝ) (-(X.discountedLoad P e + I.rho2 * X.normalized 1 e))
  exact ⟨by linarith,fun _ => by linarith⟩

noncomputable def count (E : Finset A) : ℕ := by
  classical
  exact (E.filter (fun e => X.discountedLoad P e < 0)).card

theorem sum_limit (E : Finset A) :
    (∑ e ∈ E, penalty X P e) ≤ count X P E * I.e3 ∧
      (count X P E : ℤ) ≤ P.arcCount E := by
  classical
  have h := Finset.sum_le_sum (s := E) (fun e _ => (limit X P e).1)
  have h' := Finset.sum_le_sum (s := E) (fun e _ => (limit X P e).2)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h h'
  exact ⟨h,h'⟩

theorem master (a : A) (k : ℤ) (W : SingleCapWitness X P a k) :
    let E := inCut tail head W.set
    let rhs := ((k+1 : ℤ) : ℝ) * I.c -
      I.rho2 * (X.normalized 1 a + (if I.terminal 1 ∈ W.set then 1 else 0) -
        if I.source ∈ W.set then 1 else 0)
    ∀ t : ℝ, (∑ e ∈ E, penalty X P e) ≤ t →
      rhs - t ≤ X.discountedLoad P a ∧
      ((∃ e ∈ E, X.discountedLower P e ≠ 0) → rhs - t < X.discountedLoad P a) := by
  intro E rhs t ht
  have hv : ((k+1 : ℤ) : ℝ) ≤
      (∑ v ∈ W.set, lowerSupply tail head I v : ℤ) +
        ((∑ e ∈ E, X.discountedLower P e : ℤ) : ℝ) := by
    exact_mod_cast W.integer_violation
  have hb := mul_le_mul_of_nonneg_right hv (show 0 ≤ I.c from I.e2_pos.le)
  have hh : ∑ e ∈ E, corrected X P e =
      X.discountedLoad P a - I.c * ((∑ v ∈ W.set, lowerSupply tail head I v : ℤ) : ℝ) +
      I.rho2 * (X.normalized 1 a + (if I.terminal 1 ∈ W.set then 1 else 0) -
        if I.source ∈ W.set then 1 else 0) + ∑ e ∈ E, penalty X P e := by
    unfold corrected E
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      discountedLoad_inCut_sum X P _ _ W.unique_exit,
      normalizedSecond_inCut_sum X _ _ W.unique_exit]
  have hl (e) (_ : e ∈ E) := (point X P e).1
  unfold rhs
  constructor
  · have h := Finset.sum_le_sum hl
    rw [← Finset.mul_sum,← Int.cast_sum] at h
    linarith
  · rintro ⟨e,he,hp⟩
    have h := Finset.sum_lt_sum hl ⟨e,he,(point X P e).2 hp⟩
    rw [← Finset.mul_sum,← Int.cast_sum] at h
    linarith

theorem original_count (a : A) (k : ℤ) (W : SingleCapWitness X P a k) :
    let E := inCut tail head W.set
    let lower := ((k+1 : ℤ) : ℝ) * I.c -
      (count X P E : ℝ) * I.e3 -
      I.rho2 * (X.normalized 1 a + (if I.terminal 1 ∈ W.set then 1 else 0) -
        if I.source ∈ W.set then 1 else 0)
    lower ≤ X.discountedLoad P a ∧
      ((∃ e ∈ E, X.discountedLower P e ≠ 0) → lower < X.discountedLoad P a) ∧
      (I.source ∈ W.set → (count X P E : ℤ) ≤ P.flow a) := by
  intro E lower
  have h := master X P a k W _ (sum_limit X P E).1
  refine ⟨?_,?_,?_⟩
  · unfold lower
    linarith [h.1]
  · intro he
    unfold lower
    linarith [h.2 he]
  · intro hs
    have hc := P.crossing_count W.set
    rw [W.unique_exit,DirectedPath.arcCount,Finset.sum_singleton,if_pos hs] at hc
    apply (sum_limit X P E).2.trans
    unfold E
    split_ifs at hc <;> omega


end Msverify.K3.Negative
