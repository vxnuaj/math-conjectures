import Ferrers.Pair
open Matrix Finset
noncomputable section
namespace Ferrers
variable {J X : Type} [Fintype J] [LinearOrder J] [Fintype X] [DecidableEq X]

omit [LinearOrder J] in
theorem moment (S : J → Finset X) (p : J → ℝ) (Q : J → Matrix X X ℝ)
    (h : ∀ j k, ((Q j)ᴴ * Q k).trace = (↑(S j ∩ S k).card : ℝ)) :
    ∑ i, ∑ l, (mix Q p i l)^2 = ∑ i, (load S p i)^2 := by
  have e : ∑ i, ∑ l, (mix Q p i l)^2 = ((mix Q p)ᴴ * mix Q p).trace := by
    rw [sum_comm]
    simp [Matrix.trace,Matrix.mul_apply,sq]
  rw [e]
  simp only [mix,conjTranspose_sum,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,h,smul_eq_mul,
    load,sq,sum_mul_sum]
  rw [sum_comm (f := fun i j => ∑ k, (if i ∈ S j then p j else 0) *
    (if i ∈ S k then p k else 0))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := (univ : Finset X))]
  apply sum_congr rfl
  intro k _
  have e (i : X) : (if i ∈ S j then p j else 0) * (if i ∈ S k then p k else 0) =
      if i ∈ S j ∩ S k then p j * p k else 0 := by
    by_cases hj : i ∈ S j <;> by_cases hk : i ∈ S k <;> simp [hj,hk]
  simp only [e,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem stack_factor (W : Matrix X X ℝ) (S : J → Finset X)
    (h : ∀ j, Free W (S j)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    (stack p S (Wᴴ * W)).det =
    (∏ j, vol W (S j)) * (1 - mix (fun j => spanP W (S j)) p).det := by
  rw [← unstack]
  exact split_det p hp (fun j => cols W (S j)) h

theorem glue_sorted {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (ht : ∀ i j, j < i → W i j = 0) (S : J → Finset (Fin n))
    (h : ∀ j, Free W (S j)) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ord : Antitone (load S p))
    (he : ∀ j k, vol W (S j ∪ S k) * vol W (S j ∩ S k) = vol W (S j) * vol W (S k)) :
    (stack p S (Wᴴ * W)).det = (∏ j, vol W (S j)) * vert S p := by
  let Q := fun j => spanP W (S j)
  have hq := fun j => (proj_cut W (h j)).1
  have dom : Dominates (fun i => mix Q p i i) (load S p) := by
    simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact flag_dominates Q p hp S hq (fun j => cols W (S j)) h
      (fun j => proj_maps _ (h j)) (fun _ _ _ h => ht _ _ h)
  have hm := moment S p Q fun j k => by
    unfold Q
    rw [(hq j).symm.eq]
    exact trace_pair W (h j) (h k) (he j k)
  have hr := square_rigidity _ _ ord
    (fun _ => sum_nonneg fun j _ => by split <;> [exact hp _; exact le_rfl]) dom hm
  rw [stack_factor W S h p hp]
  change _ * (1 - mix Q p).det = _
  rw [hr,← diagonal_one,diagonal_sub,det_diagonal]
  rfl

omit [Fintype X] in
theorem cut_transport {Y : Type} [DecidableEq Y] (G : Matrix X X ℝ)
    (f : Y ≃ X) (A : Finset X) (T : Finset Y) (mem : ∀ i, i ∈ T ↔ f i ∈ A) :
    (cut (G.submatrix f f) T).det = (cut G A).det := by
  let g : T ≃ A :=
    { toFun := fun i => ⟨f i.val,(mem _).mp i.property⟩
      invFun := fun x => ⟨f.symm x.val,(mem _).mpr (by simp)⟩
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  exact det_submatrix_equiv_self g (cut G A)

theorem stack_glue (S : J → Finset X) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (G : Matrix X X ℝ) (hg : G.PosSemidef)
    (h : ∀ j, 0 < (cut G (S j)).det)
    (he : ∀ j k, (cut G (S j ∪ S k)).det * (cut G (S j ∩ S k)).det =
      (cut G (S j)).det * (cut G (S k)).det) :
    (stack p S G).det = (∏ j, (cut G (S j)).det) * vert S p := by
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
  have hpair (j l) : vol W (T j ∪ T l) * vol W (T j ∩ T l) = vol W (T j) * vol W (T l) := by
    rw [trans (S j ∪ S l) _ (by simp only [mem_union,mem,implies_true]),
      trans (S j ∩ S l) _ (by simp only [mem_inter,mem,implies_true]),ev,ev]
    exact he j l
  have ver : vert T p = vert S p := Fintype.prod_equiv f _ _ fun i => by simp only [load,mem]
  have res := glue_sorted W ht T fr p hp ord hpair
  simp only [hw,eq,det_submatrix_equiv_self,ev,ver] at res
  exact res
end Ferrers
