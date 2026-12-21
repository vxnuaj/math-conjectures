import Extension.Budget
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

def deficit (s : Finset I) (P : Rel V) := -Real.log (minor w o s P / Hbox w o s P)
def excess (s : Finset I) (P : Rel V) (i : I) (a b : V i) :=
  charge (minor w o (s.erase i) (atLabel i a P)) (minor w o (s.erase i) (atLabel i b P))
    (minor w o (s.erase i) (step false i a b P)) (minor w o (s.erase i) (step true i a b P))

theorem deficit_nn (h : 0 < minor w o s P) : 0 ≤ deficit w o s P := by
  have k := kernel_bound o s w P
  exact neg_nonneg.mpr (Real.log_nonpos (div_pos h (h.trans_le k)).le
    ((div_le_one (h.trans_le k)).mpr k))

theorem slice_pos (hi : i ∈ s) (h : 0 < minor w o s P) (a : V i) :
    0 < minor w o (s.erase i) (atLabel i a P) := by
  have hp := h.trans_le (kernel_bound o _ w _)
  have h' := (div_pos h hp).trans_le (single_loss w o hi hp a)
  simpa using (lt_div_iff₀ ((split_pos w o hi hp).1 a)).mp h'

theorem budget (hi : i ∈ s) (h : 0 < minor w o s P) :
    (∑ a, deficit w o (s.erase i) (atLabel i a P)) +
    (∑ a, ∑ b, w.p i a * w.p i b * excess w o s P i a b)/2 ≤ deficit w o s P := by
  have hp := h.trans_le (kernel_bound o _ w _)
  let dec : DecidableEq (V i) := inferInstance
  let lo := LinearOrder.lift' (Fintype.equivFin (V i)) (Fintype.equivFin _).injective
  letI ord : LinearOrder (V i) := { lo with
    toDecidableEq := dec
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h := @LinearOrder.compare_eq_compareOfLessAndEq _ lo a b
      convert h using 2 }
  let t := s.erase i
  let H := fun a => Hbox w o t (atLabel i a P)
  let S := pieces o t i P
  let G := w.gram t id
  have hn : i ∉ t := notMem_erase _ _
  let e := glueEquiv o t i hn P
  let sub := fun x : ((grid o (insert i t)).filter P) => x.val
  have eq : stack (w.p i) S G = (w.gram (insert i t) sub).submatrix e e := by
    ext ⟨a,x⟩ ⟨b,y⟩
    exact (kernel_insert t i w hn x.val y.val a b).symm
  have ed : minor w o s P = (stack (w.p i) S G).det := by
    rw [eq,det_submatrix_equiv_self]
    change minor w o s P = minor w o (insert i t) P
    rw [show insert i t = s from insert_erase hi]
  have eh : Hbox w o s P = (∏ a, H a) * vert S (w.p i) := by
    conv_lhs => rw [← insert_erase hi,H_split o _ _ w hn]
    rfl
  have ec (Q : Rel V) : minor w o t Q = (cut G ((grid o t).filter Q)).det := rfl
  have eu (a b : V i) : minor w o t (step false i a b P) = (cut G (S a ∪ S b)).det := by
    rw [ec,(filter_step o t i P a b).1]
  have ei (a b : V i) : minor w o t (step true i a b P) = (cut G (S a ∩ S b)).det := by
    rw [ec,(filter_step o t i P a b).2]
  obtain ⟨hh,hl⟩ := split_pos w o hi hp
  have hpos := fun a => (w.pos i a).le

  let D := fun a => minor w o t (atLabel i a P)
  have hd (a) : 0 < D a := slice_pos w o hi h _
  have hcut (a) : D a = (cut G (S a)).det := rfl
  have bound := stack_budget S _ hpos (w.total i) hl G (w.gram_psd t id)
    (fun a => (hd a).trans_eq (hcut a))
  rw [← ed] at bound
  simp only [← hcut, ← eu, ← ei] at bound
  let z := ∑ a, ∑ b, w.p i a * w.p i b * excess w o s P i a b
  have le : minor w o s P / Hbox w o s P ≤ (∏ a, D a / H a) * Real.exp (-z/2) := by
    rw [eh,prod_div_distrib,div_le_iff₀ (mul_pos (prod_pos fun a _ => hh a) (vert_pos S _ hl))]
    apply bound.trans_eq
    have nn : (∏ a, H a) ≠ 0 := (prod_pos fun a _ => hh a).ne'
    change (∏ a, D a) * vert S (w.p i) * Real.exp (-z/2) = _
    field_simp
    rfl
  have l := Real.log_le_log (div_pos h hp) le
  have nn (a) : 0 < D a / H a := div_pos (hd a) (hh a)
  rw [Real.log_mul (prod_pos fun a _ => nn a).ne' (Real.exp_pos _).ne',
    Real.log_prod (fun a _ => (nn a).ne'), Real.log_exp] at l
  change (∑ a, -Real.log (D a / H a)) + z/2 ≤ -Real.log _
  rw [sum_neg_distrib]
  linarith only [l]
end Ferrers.Stab
