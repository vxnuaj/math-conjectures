import Ferrers.Uniform
open Finset Matrix
noncomputable section
namespace Ferrers
variable {m : ℕ} {J : Type} [Fintype J] (C : J → Finset (Fin m))

theorem crossing_flip :
    (∑ a, ∑ b, (↑(C a \ C b).card : ℝ) * (C b \ C a).card) = 2 * crossings C := by
  have h : (∑ i, ∑ j, skew C i j * skew C j i) = 2 * crossings C := by
    rw [two_mul]
    unfold crossings
    conv_rhs => rhs; rw [sum_comm]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with l|e|r
    · simp [l,l.not_gt]
    · subst j;simp [skew]
    · simp [r,r.not_gt,mul_comm]
  rw [← h]
  have e (A B : Finset (Fin m)) : (↑(A \ B).card : ℝ) =
      ∑ i, if i ∈ A ∧ i ∉ B then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext; simp
  simp only [e,skew,sum_mul_sum]
  -- Interchange the two pairs of summation indices.
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type' (f := fun i j => ∑ a, ∑ b,
    (if i ∈ C a ∧ j ∉ C a then (1:ℝ) else 0) * (if j ∈ C b ∧ i ∉ C b then 1 else 0))]
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
  rintro ⟨⟨a,b⟩,i,j⟩
  simp only [Equiv.prodComm_apply]
  by_cases h1 : i ∈ C a <;> by_cases h2 : i ∈ C b <;>
    by_cases h3 : j ∈ C a <;> by_cases h4 : j ∈ C b <;> simp [h1,h2,h3,h4]

theorem crossing_compl : crossings (fun a => (C a)ᶜ) = crossings C := by
  have h (i j : Fin m) : skew (fun a => (C a)ᶜ) i j = skew C j i := by
    simp [skew,and_comm]
  simp only [crossings,h,mul_comm]

theorem load_square (p : J → ℝ) :
    ∑ i, load C p i ^ 2 = ∑ a, ∑ b, p a * (p b * (↑(C a ∩ C b).card : ℝ)) := by
  simp only [load,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  have e (i : Fin m) : (if i ∈ C j then p j else 0) * (if i ∈ C k then p k else 0) =
      if i ∈ C j ∩ C k then p j * p k else 0 := by
    by_cases hj : i ∈ C j <;> by_cases hk : i ∈ C k <;> simp [hj,hk]
  simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem graph_excess (W : Matrix (Fin m) (Fin m) ℝ) (hw : Wᴴ * W = uniformG m)
    (hm : 0 < (m:ℝ)) (h : ∀ a, Free W (C a)) (r : ℝ) (hr : 0 ≤ r) :
    let M := mix (fun a => spanP W (C a)) (fun _ => r)
    r * (r * (2 * crossings C / (m:ℝ)^2)) ≤
      (M*M).trace - ∑ i, load C (fun _ => r) i ^ 2 := by
  rw [← crossing_flip,load_square]
  simp only [mix,sum_mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    smul_eq_mul,← sum_sub_distrib]
  simp only [sum_div,mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [le_sub_iff_add_le,← mul_add,← mul_add,add_comm _ (↑(C a ∩ C b).card : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (uniform_overlap W hw hm
    (h a) (h b)) hr) hr
end Ferrers
