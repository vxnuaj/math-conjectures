import EvenKhintchine.EntropyPath

noncomputable section
namespace EK.Four
open Finset Real

def nz (a : V) := univ.filter fun i => a i ≠ 0
def information (a : V) := ∑ i, ent (a i^2)

private theorem deriv_info (a : V) :
    HasDerivAt (fun r : ℝ => ∑ i, (a i^2)^r) (information a) 1 := by
  apply HasDerivAt.fun_sum
  intro i _
  by_cases h : a i = 0
  · simp only [h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ent,zero_mul]
    apply (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr using zero_rpow (ne_of_gt hr)
  simpa [ent,mul_comm] using
    HasDerivAt.const_rpow (sq_pos_of_ne_zero h) (hasDerivAt_id' (1:ℝ))

theorem entropy_formula (a : V) (ha : ∑ i, a i^2 = 1) :
    entropy a = log 2 + (information (reflect (had a)) + information (had a))/4 := by
  have hd : HasDerivAt (moment a) (entropy a) (2*1) := by simpa using deriv_moment a
  have hl := hd.comp (1:ℝ) (show HasDerivAt (fun r : ℝ => 2*r) 2 1 by
    simpa using (hasDerivAt_id' (1:ℝ)).const_mul 2)
  have hr := ((HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 4)
    (hasDerivAt_id' (1:ℝ))).div_const 8).mul ((deriv_info (reflect (had a))).add (deriv_info (had a)))
  have he := hl.unique (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall (formula a)))
  simp only [mul_one,rpow_one,Pi.add_apply,norm,had_unit a ha,
    show log 4 = 2*log 2 by have hh := log_pow 2 2; norm_num at hh; exact hh] at he
  linarith

theorem support_equation (y : V) (hy : ∑ i, y i ^ 2 = 1)
    (he : information (reflect y) + information y = -2*log 2) :
    ((nz (reflect y)).card : ℝ) = 4 * ∑ i, (y i^2)^2 := by
  let p := fun i => reflect y i^2
  let q := fun i => y i^2
  have hp : ∑ i, p i = 1 := (norm y).trans hy
  have hq : ∑ i, q i = 1 := hy

  let w : Fin 4 × Fin 3 → ℝ := fun a => ![p a.1,1-p a.1,-1] a.2
  let x : Fin 4 × Fin 3 → ℝ := fun a => ![p a.1,p a.1,1/4] a.2
  let d : Fin 4 × Fin 3 → ℝ := fun a => ![1-p a.1,-p a.1,q a.1-1/4] a.2
  have hx : ∀ i, 0 ≤ x i := by
    rintro ⟨i,j⟩; fin_cases j <;> norm_num [x,p] <;> positivity
  have hd : ∀ i, 0 ≤ x i+d i := by
    rintro ⟨i,j⟩; fin_cases j <;> norm_num [x,d,q]; nlinarith [sq_nonneg (y i)]
  have h0 : ∑ i, w i*d i*(log (x i)+1) = 0 := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
    have h (i) : p i*(1-p i)*(log (p i)+1)+(1-p i)* -p i*(log (p i)+1) = 0 := by ring
    simp only [h,zero_add,neg_mul,sum_neg_distrib,← sum_mul]
    norm_num [hq]
  have hz : ∀ i, x i = 0 → w i = 0 ∨ d i = 0 := by
    rintro ⟨i,j⟩; fin_cases j <;> norm_num [x,w,d] <;> aesop
  have ht : (∑ i, w i * ent (x i)) = ∑ i, w i * ent (x i+d i) := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
    have h (i) : p i*ent (p i)+(1-p i)*ent (p i) = ent (p i) := by ring
    have hu : ent (1/4) = -log 2/2 := by
      unfold ent
      rw [log_div (by norm_num) (by norm_num),log_one,show log 4 = 2*log 2 by have hh := log_pow 2 2; norm_num at hh; exact hh]
      ring
    simp only [h,hu,add_sub_cancel,add_neg_cancel,show ent 1 = 0 by simp [ent],
      show ent 0 = 0 by simp [ent],mul_zero,zero_add,neg_one_mul,sum_add_distrib,sum_neg_distrib]
    norm_num
    change (∑ i, ent (p i)) + (∑ i, ent (q i)) = _ at he
    linarith
  have h := entropy_path w x d hx hd hz h0 (by
    intro z hz t ht
    have hh := compare y hy hz ht
    rw [← sub_nonneg,← sum_sub_distrib] at hh
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,neg_one_mul,neg_div,sub_eq_add_neg,left,right,p,q]
      using hh) ht
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
    Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ] at h
  have hi (i) : p i*(1-p i)^2/p i+(1-p i)*(-p i)^2/p i + -1*(q i-1/4)^2/(1/4) =
      (if reflect y i ≠ 0 then (1:ℝ) else 0) - p i - 4*(q i)^2 + 2*q i - 1/4 := by
    by_cases hh : reflect y i = 0
    · simp [p,hh]; ring
    · rw [if_pos hh]
      have hn : p i ≠ 0 := pow_ne_zero _ hh
      field_simp
      ring
  simp_rw [hi] at h
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hq,hp,← sum_filter] at h
  norm_num at h
  unfold nz
  change _ = 4 * ∑ i, (q i)^2
  linarith
end EK.Four
