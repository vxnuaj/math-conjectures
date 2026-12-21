import Ferrers.Loss
import Ferrers.Mixed
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem D_nn (s : Finset I) (P : Rel V) : 0 ≤ minor w o s P :=
  (w.gram_psd s _).det_nonneg
theorem H_nn (s : Finset I) (P : Rel V) : 0 ≤ Hbox w o s P :=
  (D_nn w o s P).trans (kernel_bound o s w P)

theorem split_pos (hi : i ∈ s) (hp : 0 < Hbox w o s P) :
    (∀ a : V i, 0 < Hbox w o (s.erase i) (atLabel i a P)) ∧
    ∀ x, load (pieces o (s.erase i) i P) (w.p i) x < 1 := by
  let t := s.erase i
  let H := fun a => Hbox w o t (atLabel i a P)
  let S := pieces o t i P
  have hl (x) : load S (w.p i) x ≤ 1 :=
    (sum_le_sum (fun a _ => by split <;> [exact le_rfl;exact (w.pos i a).le])).trans (w.total i)
  have pos : 0 < (∏ a, H a) * vert S (w.p i) := by
    rw [← insert_erase hi,H_split o _ _ w (notMem_erase _ _)] at hp
    exact hp
  have nn (a) : 0 ≤ H a := H_nn w o t _
  constructor
  · intro a
    refine (nn a).lt_of_ne fun z => pos.ne' ?_
    rw [prod_eq_zero (mem_univ a) z.symm,zero_mul]
  intro x
  refine (hl x).lt_of_ne fun z => pos.ne' ?_
  rw [vert,prod_eq_zero (mem_univ x) (sub_eq_zero.mpr z.symm),mul_zero]

theorem filter_step (t : Finset I) (i : I) (P : Rel V) (a b : V i) :
    (grid o t).filter (step false i a b P) = pieces o t i P a ∪ pieces o t i P b ∧
    (grid o t).filter (step true i a b P) = pieces o t i P a ∩ pieces o t i P b := by
  constructor <;> ext <;> simp [step,pieces,atLabel] <;> tauto

theorem assembly (hi : i ∈ s) (hp : 0 < Hbox w o s P) :
    (∀ a b : V i, a ≠ b → minor w o s P / Hbox w o s P ≤ 1 - w.odds i a b *
      (1 - minor w o (s.erase i) (step false i a b P) * minor w o (s.erase i) (step true i a b P) /
      (Hbox w o (s.erase i) (atLabel i a P) * Hbox w o (s.erase i) (atLabel i b P)))) ∧
    ((∀ a : V i, minor w o (s.erase i) (atLabel i a P) =
      Hbox w o (s.erase i) (atLabel i a P)) →
      (∀ a b : V i, minor w o (s.erase i) (step false i a b P) *
        minor w o (s.erase i) (step true i a b P) =
        Hbox w o (s.erase i) (atLabel i a P) * Hbox w o (s.erase i) (atLabel i b P)) →
      minor w o s P = Hbox w o s P) := by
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
  constructor
  · intro a b ne
    rw [ed,eh,eu,ei]
    have sum := w.pair_sum i ne
    have pa := w.pos i a
    have pb := w.pos i b
    exact stack_loss S _ hpos (w.total i) hl G (w.gram_psd t id) H hh
      (fun a => kernel_bound o t w (atLabel i a P)) ne _ (div_mul_cancel₀ _
        (mul_pos (show 0 < 1-w.p i a by linarith) (show 0 < 1-w.p i b by linarith)).ne')
      (w.bounds i ne).1.le (w.bounds i ne).2
  · intro h hpair
    have ee (a) : (cut G (S a)).det = H a := h a
    rw [ed,eh,stack_glue S _ hpos G (w.gram_psd t id) (fun a => (hh a).trans_eq (ee a).symm)]
    · simp only [ee]
    · intro a b
      rw [← eu,← ei,ee,ee]
      exact hpair a b
end Ferrers
