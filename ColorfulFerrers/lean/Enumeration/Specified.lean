import Ferrers.Specific

/-!
# A prescribed pair in the diagonal product bound

Peel off all other indices and keep the exact two-column factor.
-/

open Finset Matrix
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration
variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem peel_cut (G : Matrix X X ℝ) (hg : G.PosSemidef) (S : Finset X) (z : X)
    (hz : z ∉ S) :
    (cut G (insert z S)).det ≤ G z z * (cut G S).det := by
  let g := S.equivFin.symm
  let e := (finSuccEquiv S.card).trans
    ((Equiv.optionCongr g).trans (subtypeInsertEquivOption hz).symm)
  let f : Fin (S.card + 1) → X := fun i => (e i).val
  have he : f 0 = z := by
    unfold f e
    simp only [Equiv.trans_apply, finSuccEquiv_zero, Equiv.optionCongr_apply]
    rfl
  have hs (i : Fin S.card) : f i.succ = (g i).val := by
    unfold f e
    simp only [Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply]
    rfl
  have sm : (G.submatrix f f).submatrix Fin.succ Fin.succ = (cut G S).submatrix g g := by
    ext i j
    simp [cut, hs]
  rw [← det_submatrix_equiv_self e, ← det_submatrix_equiv_self g (cut G S)]
  have h := peel _ (hg.submatrix f)
  rw [sm, submatrix_apply, he] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (w : Law V) (s : Finset I) (x y : Point V)

omit [Fintype I] [DecidableEq I] in
theorem price_filter : price w x y s = ∏ i ∈ s with x i ≠ y i, w.odds i (x i) (y i) := by
  rw [price, prod_filter]
  exact prod_congr rfl fun i _ => by by_cases h : x i = y i <;> simp [Law.corr,h]

omit [DecidableEq I] in
theorem cut_two (ne : x ≠ y) :
    (cut (w.gram s id) {x,y}).det =
      (1 - price w x y s) * ∏ z ∈ ({x,y} : Finset (Point V)), w.gram s id z z := by
  let T : Finset (Point V) := {x,y}
  let f : Fin 2 → T := ![⟨x,by simp [T]⟩, ⟨y,by simp [T]⟩]
  have inj : Function.Injective f := by
    intro i j h
    have he := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> simp [f,ne,ne.symm] at he ⊢
  have sur : Function.Surjective f := by
    intro z
    have h : z.val = x ∨ z.val = y := by simpa only [T,mem_insert,mem_singleton] using z.property
    rcases h with h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  rw [← det_submatrix_equiv_self e, Finset.prod_pair ne]
  have h := w.two s (fun i => (f i).val)
  rw [Law.diagProd, Fin.prod_univ_two] at h
  rw [Law.diagonal, Law.diagonal]
  exact h

omit [DecidableEq I] in
theorem cut_pair (S : Finset (Point V)) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    (cut (w.gram s id) S).det ≤
      (1 - price w x y s) * ∏ z ∈ S, w.gram s id z z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have sub : ({x,y} : Finset (Point V)) ⊆ S := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    rcases sub.eq_or_ssubset with h|h
    · rw [← h, cut_two w s x y ne]
    obtain ⟨z,hz,hout⟩ := exists_of_ssubset h
    simp only [mem_insert,mem_singleton,not_or] at hout
    have h' := ih _ (erase_ssubset hz) (mem_erase.mpr ⟨Ne.symm hout.1,hx⟩)
      (mem_erase.mpr ⟨Ne.symm hout.2,hy⟩)
    have bound := peel_cut _ (w.gram_psd s id) (S.erase z) z (notMem_erase _ _)
    rw [insert_erase hz] at bound
    refine bound.trans ((mul_le_mul_of_nonneg_left h'
      (w.gram_psd s id).diag_nonneg).trans_eq ?_)
    rw [mul_left_comm, mul_prod_erase S (fun t => w.gram s id t t) hz]

/-- Proposition 5.2 with the specified pair and precisely its differing axes. -/
theorem specified_pair (o : Point V) (P : Rel V) (x y : Point V)
    (hx : P x) (hy : P y) (ne : x ≠ y) :
    minor w o univ P ≤
      (1 - ∏ i with x i ≠ y i, w.odds i (x i) (y i)) *
      ∏ z ∈ univ.filter P, w.gram univ id z z := by
  rw [← price_filter, minor, grid_full]
  exact cut_pair w univ x y _ (mem_filter.mpr ⟨mem_univ _,hx⟩)
    (mem_filter.mpr ⟨mem_univ _,hy⟩) ne

end Ferrers.Enumeration
