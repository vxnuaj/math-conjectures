import Completion.Graph

/-! All row and column orders are allowed in this comparison. -/
noncomputable section
open Finset Matrix Sum
open scoped Classical
namespace Ferrers.Bipartite
variable {A B J : Type} {m : ℕ}

/-- Missing rows in each column, in the prescribed labeling. -/
def missingRows (e : Fin m ≃ A) (f : J ≃ B) (E : Finset (A × B)) (j : J) :=
  univ.filter (fun i => (e i, f j) ∉ E)

@[simp] theorem mem_missingRows (e : Fin m ≃ A) (f : J ≃ B) (E : Finset (A × B))
    (j : J) (i : Fin m) : i ∈ missingRows e f E j ↔ (e i, f j) ∉ E := by simp [missingRows]

variable (e : Fin m ≃ A) (f : J ≃ B) (E : Finset (A × B))

theorem nested_missingRows : nested (missingRows e f E) ↔ NestedRows E := by
  rw [← columns_iff]
  simp only [nested,Finset.subset_iff,mem_missingRows,not_imp_not,NestedColumns]
  constructor
  · intro h b d
    obtain ⟨j,rfl⟩ := f.surjective b
    obtain ⟨k,rfl⟩ := f.surjective d
    exact (h j k).symm.imp (fun l a => by simpa using @l (e.symm a))
      (fun l a => by simpa using @l (e.symm a))
  intro h j k
  exact (h (f j) (f k)).symm.imp (fun l i => l (e i)) (fun l i => l (e i))

variable [Fintype A] [Fintype B]

def allowed (D : J → Finset (Fin m)) : Finset (A × B) :=
  univ.filter fun p => e.symm p.1 ∉ D (f.symm p.2)

@[simp] theorem mem_allowed (D : J → Finset (Fin m)) (a : A) (b : B) :
    (a,b) ∈ allowed e f D ↔ e.symm a ∉ D (f.symm b) := by simp [allowed]

@[simp] theorem missingRows_allowed (D : J → Finset (Fin m)) :
    missingRows e f (allowed e f D) = D := by ext; simp

@[simp] theorem allowed_missingRows :
    allowed e f (missingRows e f E) = E := by ext ⟨a,b⟩;simp

variable [Fintype J] [DecidableEq A] [DecidableEq B]

theorem row_complement (i : Fin m) :
    (graph E).degree (inl (e i)) + outdegree (missingRows e f E) i = Fintype.card J := by
  have h : (graph E).degree (inl (e i)) = (univ.filter fun j => (e i,f j) ∈ E).card := by
    apply Nat.cast_injective (R := ℝ)
    rw [← left_one,leftMass,sum_filter, ← f.sum_comp,← sum_filter]
    simp
  rw [h,outdegree]
  simp only [mem_missingRows,card_filter_add_card_filter_not,card_univ]

omit [Fintype J] in
theorem column_complement (j : J) :
    (graph E).degree (inr (f j)) + (missingRows e f E j).card = m := by
  have h : (graph E).degree (inr (f j)) = (univ.filter fun i => (e i,f j) ∈ E).card := by
    apply Nat.cast_injective (R := ℝ)
    rw [← right_one,rightMass,sum_filter,← e.sum_comp,← sum_filter]
    simp
  rw [h,missingRows,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem live_missingRows :
    Live E ↔ (∀ j, (missingRows e f E j).card < m) ∧
      (∀ i, outdegree (missingRows e f E) i < Fintype.card J) := by
  constructor
  · intro h
    exact ⟨fun j => by have := h (inr (f j));have := column_complement e f E j;omega,
      fun i => by have := h (inl (e i));have := row_complement e f E i;omega⟩
  rintro ⟨hc,hr⟩ (a|b)
  · obtain ⟨i,rfl⟩ := e.surjective a
    have := hr i
    have := row_complement e f E i
    omega
  obtain ⟨j,rfl⟩ := f.surjective b
  have := hc j
  have := column_complement e f E j
  omega

omit [DecidableEq A] [DecidableEq B] in
theorem order_rows : Antitone (outdegree (missingRows e f E)) ↔
    Monotone (fun i => (graph E).degree (inl (e i))) := by
  haveI := Classical.typeDecidableEq A
  haveI := Classical.typeDecidableEq B
  constructor <;> intro h i j l <;> have u := row_complement e f E i <;>
    have v := row_complement e f E j <;> have q := h l <;>
    (try dsimp only at q ⊢) <;> omega

omit [DecidableEq A] [DecidableEq B] in
theorem sorted_rows :
    ∃ g : Fin (Fintype.card A) ≃ A, Antitone (outdegree (missingRows g f E)) := by
  let e₀ := (Fintype.equivFin A).symm
  let r := fun i => (graph E).degree (inl (e₀ i))
  exact ⟨(Tuple.sort r).trans e₀,(order_rows _ _ _).mpr (Tuple.monotone_sort r)⟩

def missingEquiv :
    Rows (missingRows e f E) ≃ ↥(univ.filter (omitted E)) where
  toFun p := ⟨points A B (e p.2.val,f p.1),
    mem_filter.mpr ⟨mem_univ _,(mem_missingRows e f E _ _).mp p.2.property⟩⟩
  invFun p := ⟨f.symm (p.val true),e.symm (p.val false),
    (mem_missingRows e f E _ _).mpr (by rw [e.apply_symm_apply,f.apply_symm_apply];exact (mem_filter.mp p.property).2)⟩
  left_inv := by rintro ⟨j,i,h⟩;apply Sigma.ext <;> simp [Subtype.heq_iff_coe_eq]
  right_inv p := by
    apply Subtype.ext
    funext i
    cases i <;> simp

variable [Nonempty A] [Nonempty B] [LinearOrder J]

theorem stack_det (o : Point (Label A B)) :
    (stack (uniform J) (missingRows e f E) (uniformG m)).det =
      minor (normal (weight (fun _ => 1) (fun _ => 1))
        (weight_pos (fun _ => one_pos) (fun _ => one_pos))) o univ (omitted E) := by
  have ma : Fintype.card A = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have nb := Fintype.card_congr f.symm
  rw [minor,grid_full,← det_submatrix_equiv_self (missingEquiv e f E)]
  congr 1
  ext p q
  simp only [stack,axis,uniform,uniformG,Matrix.sub_apply,one_apply,vecMulVec_apply,of_apply,
    submatrix_apply,Law.gram,Fintype.prod_bool,Law.entry,normal,weight,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  change _ = ((if f p.1 = f q.1 then (1:ℝ) else 0) -
    Real.sqrt (1/(Fintype.card B : ℝ)) * Real.sqrt (1/(Fintype.card B : ℝ))) *
    ((if e p.2.val = e q.2.val then (1:ℝ) else 0) -
    Real.sqrt (1/(Fintype.card A : ℝ)) * Real.sqrt (1/(Fintype.card A : ℝ)))
  simp [ma,nb]


omit [LinearOrder J] in
theorem stack_divisor (o : Point (Label A B)) :
    (∏ j, (1 - (missingRows e f E j).card / (m:ℝ))) *
      vert (missingRows e f E) (uniform J) =
    density (normal (weight (fun _ => 1) (fun _ => 1))
      (weight_pos (fun _ => one_pos) (fun _ => one_pos))) o univ (omitted E) := by
  have ma : Fintype.card A = m := (Fintype.card_congr e.symm).trans (Fintype.card_fin m)
  have nb := Fintype.card_congr f.symm
  rw [unit_density,← e.prod_comp,← f.prod_comp,ma,nb, mul_comm,vert]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl fun i _ => ?_
    rw [weighted_load,sub_eq_iff_eq_add,← add_div,← Nat.cast_add,row_complement]
    have : 0 < Fintype.card J := nb ▸ (Fintype.card_pos (α := B))
    exact (div_self (by positivity : (Fintype.card J:ℝ) ≠ 0)).symm
  refine prod_congr rfl fun j _ => ?_
  rw [sub_eq_iff_eq_add,← add_div,← Nat.cast_add,column_complement]
  have : 0 < m := ma ▸ (Fintype.card_pos (α := A))
  exact (div_self (by positivity : (m:ℝ) ≠ 0)).symm

/-- No sorting hypothesis enters the change of labels. -/
theorem graphR_eq :
    graphR (missingRows e f E) = ferrersRatio E := by
  let o := points A B (Classical.arbitrary A,Classical.arbitrary B)
  rw [graphR,stack_det e f E o,stack_divisor e f E o,
    ← bridge _ (weight_pos (fun _ => one_pos) (fun _ => one_pos)) o]
  exact (graph_normalization (fun _ => one_pos) (fun _ => one_pos) o E).trans (weighted_one E)

end Ferrers.Bipartite
