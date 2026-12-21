import Ferrers
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

def wt (x : Point V) := ∏ j, w.p j (x j)
def prob (E : Point V → Point V → Prop) : ℝ :=
  ∑ x, ∑ y, wt w x * wt w y * (if E x y then 1 else 0)

def full := ∀ i, ∑ a, w.p i a = 1

theorem sum_wt (h : full w) : ∑ x, wt w x = 1 := by
  unfold wt
  rw [← Fintype.prod_sum w.p]
  simp [show ∀ i, ∑ a, w.p i a = 1 from h]

omit [DecidableEq I] in
theorem wt_nn (x : Point V) : 0 ≤ wt w x := prod_nonneg fun _ _ => (w.pos _ _).le

theorem cap (h : full w) (E : Point V → Point V → Prop) : prob w E ≤ 1 := by
  refine (sum_le_sum (s := univ) (f := fun x => ∑ y, wt w x * wt w y * (if E x y then 1 else 0 : ℝ))
    (g := fun x => ∑ y, wt w x * wt w y) fun x _ => sum_le_sum fun y _ =>
    mul_le_of_le_one_right (mul_nonneg (wt_nn w x) (wt_nn w y)) (by split <;> simp)).trans_eq ?_
  simp_rw [← mul_sum, sum_wt w h,mul_one]
  exact sum_wt w h

theorem union_bound (E F G : Point V → Point V → Prop) (u : ∀ x y, E x y → F x y ∨ G x y) :
    prob w E ≤ prob w F + prob w G := by
  simp only [prob,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nn w _) (wt_nn w _))
  have := u x y
  split_ifs <;> norm_num
  tauto

theorem many {α : Type} (t : Finset α) (E : Point V → Point V → Prop)
    (A : α → Point V → Point V → Prop)
    (u : ∀ x y, E x y → ∃ a ∈ t, A a x y) :
    prob w E ≤ ∑ a ∈ t, prob w (A a) := by
  unfold prob
  rw [sum_comm (s := t)]
  apply sum_le_sum
  intro x _
  rw [sum_comm (s := t)]
  apply sum_le_sum
  intro y _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (wt_nn w _) (wt_nn w _))
  split
  · rename_i h
    obtain ⟨a,ha,yes⟩ := u x y h
    exact (if_pos yes : (if A a x y then (1:ℝ) else 0) = 1).ge.trans
      (single_le_sum (f := fun b => if A b x y then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) ha)
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem redraw (h : full w) (i : I) (f : Point V → ℝ) :
    (∑ x, wt w x * f x) = ∑ a, w.p i a * ∑ x, wt w x * f (update x i a) := by
  let flip : V i × Point V → V i × Point V := fun t => (t.2 i, update t.2 i t.1)
  have inv : Involutive flip := by rintro ⟨a,x⟩;simp [flip]
  calc
    _ = ∑ a, w.p i a * ∑ x, wt w x * f x := by rw [← sum_mul,h i,one_mul]
    _ = _ := by
      simp only [mul_sum]
      rw [← Fintype.sum_prod_type' (f := fun a x => w.p i a * (wt w x * f x)),
          ← Fintype.sum_prod_type' (f := fun a x => w.p i a * (wt w x * f (update x i a)))]
      refine Fintype.sum_equiv inv.toPerm _ _ ?_
      rintro ⟨a,x⟩
      change w.p i a * (wt w x * f x) =
        w.p i (x i) * (wt w (update x i a) * f (update (update x i a) i (x i)))
      have aux (z : Point V) : wt w z = w.p i (z i) * ∏ j ∈ univ.erase i, w.p j (z j) :=
        (mul_prod_erase _ _ (mem_univ i)).symm
      have equ : (∏ j ∈ univ.erase i, w.p j (update x i a j)) =
          ∏ j ∈ univ.erase i, w.p j (x j) :=
        prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
      rw [aux,aux,equ];simp;ring

theorem cond (h : full w) (i : I) (E : Point V → Point V → Prop) :
    prob w E = ∑ a, ∑ b, w.p i a * w.p i b *
      prob w (fun x y => E (update x i a) (update y i b)) := by
  simp only [prob,mul_assoc,← mul_sum]
  rw [redraw w h i]
  apply sum_congr rfl
  intro a _
  congr 1
  conv_lhs => arg 2; ext x; arg 2; rw [redraw w h i]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

end Ferrers.Stab
