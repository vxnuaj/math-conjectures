import CenteredAtom
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix ComplexConjugate
namespace Mass.Flat
variable {n r N : ℕ}

theorem boxChar (a : ℤ) (t : R N) :
    ∑ k ∈ Icc a (a+N), chi t k = if t = 0 then ((N+1:ℕ):ℂ) else 0 := by
  have e : ∑ k ∈ Icc a (a+N), chi t k =
      chi t a * ∑ x : R N, ZMod.stdAddChar (x*t) := by
    rw [mul_sum]
    refine sum_bij' (fun z _ => ((z-a:ℤ) : R N)) (fun x _ => a+(x.val:ℤ))
      (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro x _
      have := ZMod.val_lt x
      rw [mem_Icc]; omega
    · intro z hz
      rw [mem_Icc] at hz
      rw [ZMod.val_intCast,Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · intro x _
      rw [add_sub_cancel_left,Int.cast_natCast,ZMod.natCast_zmod_val]
    · intro z _
      simp only [chi,← AddChar.map_add_eq_mul,Int.cast_sub]
      congr 1
      ring
  rw [e,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (N+1)), ZMod.card]
  split
  · subst t; simp [chi]
  · simp

def peak (p : Law) : ℝ := if p.variance = 0 then 1 else (√p.variance)⁻¹

theorem peakMajor (p : Law) (z : ℤ) : p.p z ≤ peak p := by
  unfold peak
  split
  · exact (p.prob.summable.le_tsum z (fun i _ => p.nonneg i)).trans p.prob.tsum_eq.le
  · rename_i nz
    have v := lt_of_le_of_ne p.vnn (Ne.symm nz)
    rw [← one_div,le_div_iff₀ (sqrt_pos.mpr v)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_sqrt v.le]
    linarith [atomVariance p z,p.nonneg z]

theorem peakSq (p : Law) : p.variance * peak p ^ 2 ≤ 1 := by
  unfold peak
  split
  · rename_i z; simp [z]
  · rename_i nz
    rw [inv_pow,sq_sqrt p.vnn,mul_inv_cancel₀ nz]

theorem capGrid (A : Mat r n) (l u : Vec n) (w : Fin n → ℤ → ℝ)
    (nn : ∀ i k, 0 ≤ w i k) (y : Vec r) (N : ℕ) :
    ((N+1:ℕ):ℝ)^r * count A l u w y ≤
      ∑ t : Grid N r, ∏ i, ‖∑ k ∈ Icc (l i) (u i), (w i k : ℂ) * chi (freq A t i) k‖ := by
  let Z : ℝ := ∑ x ∈ Icc l u, wt w x *
    (if ∀ i, ((A *ᵥ x - y) i : R N) = 0 then ((N+1:ℕ):ℝ)^r else 0)
  have h : ((N+1:ℕ):ℝ)^r * count A l u w y ≤ Z := by
    rw [count,fiber,sum_filter,mul_sum]
    apply sum_le_sum
    intro x _
    have : 0 ≤ wt w x := prod_nonneg fun i _ => nn _ _
    by_cases e : A *ᵥ x = y
    · simp [e,mul_comm]
    · rw [if_neg e,mul_zero]
      split <;> positivity
  refine h.trans ((le_abs_self Z).trans ?_)
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  have eq : (Z:ℂ) = ∑ t : Grid N r, ∑ x ∈ Icc l u,
      (wt w x:ℂ) * phase t (A *ᵥ x - y) := by
    rw [sum_comm]
    simp only [Z,Complex.ofReal_sum,Complex.ofReal_mul,← mul_sum,ortho,apply_ite
      (fun x : ℝ => (x : ℂ)),Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_zero]
  rw [eq]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro t _
  simp only [← phaseDiff,← mul_assoc,← sum_mul,norm_mul]
  have one : ‖conj (phase t y)‖ = 1 := by simp [phase,chi,norm_prod,ZMod.stdAddChar_apply]
  rw [one,mul_one,← norm_prod,prod_univ_sum (fun i => Icc (l i) (u i))
    (fun i k => (w i k:ℂ) * chi (freq A t i) k)]
  simp only [phaseAction,wt,Complex.ofReal_prod,prod_mul_distrib]
  exact le_rfl

end Mass.Flat
