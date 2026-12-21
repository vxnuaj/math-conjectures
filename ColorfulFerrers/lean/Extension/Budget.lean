import Ferrers
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]

def charge (a b u i : ℝ) := 1 - u*i/(a*b)

theorem charge_bound (W : Matrix X X ℝ) {A B : Finset X} (ha : Free W A) (hb : Free W B) :
    charge (vol W A) (vol W B) (vol W (A ∪ B)) (vol W (A ∩ B)) ≤
    (spanP W A * spanP W B).trace - (↑(A ∩ B).card : ℝ) := by
  have hr := residual_proj W ha (show A ∩ B ⊆ A from inter_subset_left)
  obtain ⟨l,r⟩ := compression hr (proj_cut W hb).1
  have tl := trace_lower _ l r
  have pos : 0 < vol W A * vol W B := mul_pos (PosDef.det_pos ha) (PosDef.det_pos hb)
  unfold charge
  rw [← overlap_eq W ha hb, mul_div_cancel_left₀ _ pos.ne']
  apply tl.trans_eq
  rw [trace_mul_cycle,hr.square,Matrix.sub_mul,(contain W hb inter_subset_right).2,
      trace_sub,(proj_cut W (Free.mono W ha inter_subset_left)).2]

theorem sorted_budget {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (ht : ∀ i j, j < i → W i j = 0) (S : J → Finset (Fin n))
    (h : ∀ j, Free W (S j)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (tot : ∑ j, p j ≤ 1) (hl : ∀ i, load S p i < 1) (ord : Antitone (load S p)) :
    (stack p S (Wᴴ * W)).det ≤
    (∏ j, vol W (S j)) * vert S p * Real.exp (-(∑ a, ∑ b, p a * p b *
      charge (vol W (S a)) (vol W (S b)) (vol W (S a ∪ S b)) (vol W (S a ∩ S b)))/2) := by
  let Q := fun j => spanP W (S j)
  let M := mix Q p
  have hq (a) : Projection (Q a) := (proj_cut W (h a)).1
  have ps : M.PosSemidef := by
    have aux (s : Finset J) : (∑ a ∈ s, p a • Q a).PosSemidef := by
      induction s using Finset.induction_on with
      | empty => rw [sum_empty];exact .zero
      | @insert a s ha ih => rw [sum_insert ha];exact ((hq a).psd.smul (hp a)).add ih
    exact aux univ
  have dom : Dominates (fun i => M i i) (load S p) := by
    simp only [M,mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact flag_dominates Q p hp S hq (fun a => cols W (S a)) h
      (fun j => proj_maps _ (h j)) (fun _ _ _ h => ht _ _ h)
  have hb (i) : 0 ≤ load S p i ∧ load S p i < 1 :=
    ⟨sum_nonneg fun _ _ => by split <;> [exact hp _;exact le_rfl], hl i⟩
  have bound := moment_bound M ps (avg_psd Q hq p hp tot) _ ord hb dom
  rw [stack_factor W S h p hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => (PosDef.det_pos (h j)).le)
  rw [mul_comm (vert S p),← div_le_iff₀ (vert_pos S p hl)]
  refine bound.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num)))
  rw [load_square]
  simp only [M,mix,sum_mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,
    smul_eq_mul,← sum_sub_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  exact (mul_le_mul_of_nonneg_left (charge_bound W (h a) (h b))
    (mul_nonneg (hp a) (hp b))).trans_eq (by unfold Q;ring)

theorem stack_budget (S : J → Finset X) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (tot : ∑ j, p j ≤ 1) (hl : ∀ i, load S p i < 1)
    (G : Matrix X X ℝ) (hg : G.PosSemidef)
    (h : ∀ j, 0 < (cut G (S j)).det) :
    (stack p S G).det ≤ (∏ j, (cut G (S j)).det) * vert S p *
    Real.exp (-(∑ a, ∑ b, p a * p b * charge (cut G (S a)).det (cut G (S b)).det
      (cut G (S a ∪ S b)).det (cut G (S a ∩ S b)).det)/2) := by
  let n := Fintype.card X
  let e := (Fintype.equivFin X).symm
  let a : Fin n → ℝ := fun i => - load S p (e i)
  let f := (Tuple.sort a).trans e
  let T : J → Finset (Fin n) := fun j => univ.filter fun i => f i ∈ S j
  have mem (i j) : i ∈ T j ↔ f i ∈ S j := by simp [T]
  let g (j : J) : T j ≃ S j :=
    { toFun := fun i => ⟨f i.val,(mem _ _).mp i.property⟩
      invFun := fun x => ⟨f.symm x.val,(mem _ _).mpr (by simp)⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  let k : Rows T ≃ Rows S := Equiv.sigmaCongrRight g
  have eq : stack p T (G.submatrix f f) = (stack p S G).submatrix k k := rfl
  have ord : Antitone (load T p) := by
    intro u v h
    simp only [load,mem]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort a h)
  obtain ⟨W,hw,ht⟩ := triangular _ (hg.submatrix f)
  have trans (A : Finset X) (B : Finset (Fin n)) (m : ∀ i, i ∈ B ↔ f i ∈ A) :
      vol W B = (cut G A).det := by
    rw [vol,hw];exact cut_transport G f A B m
  have ev (j) := trans (S j) (T j) (fun i => mem i j)
  have fr (j) : Free W (T j) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    change vol W (T j) ≠ 0
    rw [ev]; exact (h j).ne'
  have eu (j l) := trans (S j ∪ S l) (T j ∪ T l) (by simp only [mem_union,mem,implies_true])
  have ei (j l) := trans (S j ∩ S l) (T j ∩ T l) (by simp only [mem_inter,mem,implies_true])
  have ver : vert T p = vert S p := Fintype.prod_equiv f _ _ fun i => by simp only [load,mem]
  have lt (i) : load T p i < 1 := by simpa only [load,mem] using hl (f i)
  have res := sorted_budget W ht T fr p hp tot lt ord
  simp only [hw,eq,det_submatrix_equiv_self,ev,ver,eu,ei] at res
  exact res
end Ferrers.Stab
