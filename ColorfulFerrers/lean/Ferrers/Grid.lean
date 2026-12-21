import Ferrers.Stack
import Ferrers.Lattice

open Matrix Function Finset
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def atLabel (i : I) (a : V i) (P : Rel V) : Rel V := fun x => P (update x i a)
def pieces (o : Point V) (s : Finset I) (i : I) (P : Rel V) (a : V i) :=
  (grid o s).filter (atLabel i a P)
def lineMass (w : Law V) (P : Rel V) (i : I) (x : Point V) :=
  1 - ∑ a, if P (update x i a) then w.p i a else 0

def Hbox (w : Law V) (o : Point V) (s : Finset I) (P : Rel V) : ℝ :=
  ∏ i ∈ s, ∏ x ∈ grid o (s.erase i), lineMass w P i x

variable (o : Point V) (s : Finset I) (i : I)
theorem on_grid (x : Point V) :
    x ∈ grid o s ↔ ∀ k, k ∉ s → x k = o k := by simp [grid]

theorem up_grid {x : Point V} (hx : x ∈ grid o s) (a : V i) :
    update x i a ∈ grid o (insert i s) := by
  rw [on_grid] at *
  intro k hk
  simp only [mem_insert, not_or] at hk
  rw [update_of_ne hk.1, hx k hk.2]

theorem down_grid {x : Point V} (hx : x ∈ grid o (insert i s)) :
    update x i (o i) ∈ grid o s := by
  rw [on_grid] at *
  intro k hk
  by_cases h : k = i
  · subst k; simp
  · rw [update_of_ne h, hx k (by simp [h,hk])]

theorem prod_grid (hi : i ∉ s) (f : Point V → ℝ) :
    (∏ x ∈ grid o (insert i s), f x) =
    ∏ a : V i, ∏ y ∈ grid o s, f (update y i a) := by
  rw [← prod_product (f := fun t : V i × Point V => f (update t.2 i t.1))]
  refine prod_nbij' (fun x => (x i, update x i (o i))) (fun t => update t.2 i t.1)
    (fun x h => mem_product.mpr ⟨mem_univ _,down_grid o s i h⟩)
    (fun t h => up_grid o s i (mem_product.mp h).2 _) ?_ ?_ (by simp)
  · simp
  · rintro ⟨a,y⟩ h
    have eq := (on_grid o s y).mp (mem_product.mp h).2 i hi
    simp [← eq]

def glueEquiv (hi : i ∉ s) (P : Rel V) :
    Rows (pieces o s i P) ≃ ((grid o (insert i s)).filter P) where
  toFun x := ⟨update x.2.val i x.1, mem_filter.mpr
    ⟨up_grid o s i (mem_filter.mp x.2.property).1 _, (mem_filter.mp x.2.property).2⟩⟩
  invFun y := ⟨y.val i, ⟨update y.val i (o i), mem_filter.mpr
    ⟨down_grid o s i (mem_filter.mp y.property).1, by
      simpa [atLabel] using (mem_filter.mp y.property).2⟩⟩⟩
  right_inv := by intro y; apply Subtype.ext; simp
  left_inv := by
    rintro ⟨a,⟨y,h⟩⟩
    have eq := (on_grid o s y).mp (mem_filter.mp h).1 i hi
    simp [← eq]
    exact (Subtype.heq_iff_coe_eq (by simp)).mpr rfl

theorem H_split (w : Law V) (hi : i ∉ s) (P : Rel V) :
    Hbox w o (insert i s) P =
    (∏ a : V i, Hbox w o s (atLabel i a P)) *
      ∏ x : Point V, (1 - ∑ a, if x ∈ pieces o s i P a then w.p i a else 0) := by
  unfold Hbox
  rw [prod_insert hi, erase_insert hi, mul_comm, prod_comm (s := univ) (t := s)]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [erase_insert_of_ne ne, prod_grid o _ _ (by simp [hi])]
    simp only [lineMass, atLabel, update_comm ne]
    congr! 6
  · refine (prod_congr (s₂ := grid o s)
      (g := fun x => 1 - ∑ a, if x ∈ pieces o s i P a then w.p i a else 0)
      rfl ?_).trans (prod_subset (subset_univ _) ?_)
    · intro x hx
      simp [lineMass,pieces,hx,atLabel]
    · intro x _ hx
      simp [pieces,hx]

omit [Fintype I] in
theorem kernel_insert (w : Law V) (hi : i ∉ s) (x y : Point V) (a b : V i) :
    (w.gram (insert i s) id) (update x i a) (update y i b) =
    w.entry i a b * w.gram s id x y := by
  simp only [Law.gram, of_apply, id_eq, prod_insert hi, update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have ne : j ≠ i := fun e => hi (e ▸ hj)
  rw [update_of_ne ne,update_of_ne ne]

theorem minor_split (w : Law V) (hi : i ∉ s) (P : Rel V) :
    minor w o (insert i s) P ≤
      (∏ a : V i, minor w o s (atLabel i a P)) *
      ∏ x : Point V, (1 - ∑ a, if x ∈ pieces o s i P a then w.p i a else 0) := by
  let dec : DecidableEq (V i) := inferInstance
  let lo := LinearOrder.lift' (Fintype.equivFin (V i)) (Fintype.equivFin _).injective
  letI ord : LinearOrder (V i) := { lo with
    toDecidableEq := dec
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h := @LinearOrder.compare_eq_compareOfLessAndEq _ lo a b
      convert h using 2 }
  let S := pieces o s i P
  let G := w.gram s id
  let e := glueEquiv o s i hi P
  let sub := fun x : ((grid o (insert i s)).filter P) => x.val
  have eq : stack (w.p i) S G = (w.gram (insert i s) sub).submatrix e e := by
    ext ⟨a,x⟩ ⟨b,y⟩
    have h := (kernel_insert s i w hi x.val y.val a b).symm
    change axis (w.p i) a b * w.gram s id x.val y.val = _
    exact h
  have ps := (w.gram_psd (insert i s) sub).submatrix e
  rw [← eq] at ps
  have res := stack_bound S (w.p i) (fun a => (w.pos i a).le) (w.total i) G (w.gram_psd s id) ps
  rw [eq,det_submatrix_equiv_self] at res
  exact res

theorem kernel_bound (w : Law V) (P : Rel V) :
    minor w o s P ≤ Hbox w o s P := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    let T := (grid o ∅).filter P
    have uniq (x : T) : x.val = o :=
      funext fun j => (on_grid o ∅ _).mp (mem_filter.mp x.property).1 j (by simp)
    have eq : w.gram ∅ (fun x : T => x.val) = 1 := by
      ext x y
      have e : x = y := Subtype.ext ((uniq x).trans (uniq y).symm)
      subst y
      rw [one_apply_eq]
      simp [Law.gram]
    unfold minor Hbox
    rw [eq, det_one, prod_empty]
  | @insert i s hi ih =>
    rw [H_split o s i w hi]
    refine (minor_split o s i w hi P).trans (mul_le_mul_of_nonneg_right
      (prod_le_prod (fun a _ => (w.gram_psd s _).det_nonneg)
        (fun a _ => ih (atLabel i a P))) ?_)
    refine prod_nonneg fun x _ => sub_nonneg.mpr (le_trans (sum_le_sum ?_) (w.total i))
    intro a _
    split
    · exact le_rfl
    · exact (w.pos i a).le

end Ferrers
