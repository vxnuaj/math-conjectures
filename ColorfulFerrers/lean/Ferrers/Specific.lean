import Ferrers.AllSlices
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem box_le (A B : Rel V) (s : Finset I) :
    Hbox w o s (fun y => A y ∨ B y) * Hbox w o s (fun y => A y ∧ B y) ≤
    Hbox w o s A * Hbox w o s B := by
  simp only [Hbox,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ =>
    mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _)) (fun k _ => prod_le_prod
      (fun _ _ => mul_nonneg (lm_nn _ _ _ _) (lm_nn _ _ _ _)) (fun y _ => ?_))
  rw [line_saving]
  exact sub_le_self _ (mul_nonneg (diff_nn w A B k y) (diff_nn w B A k y))

variable (x y : Point V)
def price (s : Finset I) := ∏ j ∈ s, w.corr j (x j) (y j)
def High (s : Finset I) (P : Rel V) :=
  0 < Hbox w o s P ∧ 1 - price w x y s < minor w o s P / Hbox w o s P

omit [Fintype I] [DecidableEq I] in
theorem price_bounds (s : Finset I) : 0 < price w x y s ∧ price w x y s ≤ 1 := by
  have h (j) : 0 < w.corr j (x j) (y j) ∧ w.corr j (x j) (y j) ≤ 1 := by
    unfold Law.corr
    split
    · exact ⟨one_pos,le_rfl⟩
    · rename_i h;exact w.bounds j h
  exact ⟨prod_pos fun j _ => (h j).1,prod_le_one (fun j _ => (h j).1.le) (fun j _ => (h j).2)⟩

theorem high_step (h : High w o x y s P) (hi : i ∈ s) (q : Bool) :
    High w o x y (s.erase i) (step q i (x i) (y i) P) := by
  obtain ⟨hp,lt⟩ := h
  rw [price,← prod_erase_mul _ _ hi,Law.corr] at lt
  obtain ⟨hh,_⟩ := split_pos w o hi hp
  by_cases ne : x i = y i
  · rw [if_pos ne,mul_one] at lt
    rw [ne,repeat_step]
    exact ⟨hh _,lt.trans_le (single_loss w o hi hp _)⟩
  rw [if_neg ne] at lt
  let t := s.erase i
  let A := atLabel i (x i) P
  let B := atLabel i (y i) P
  let U := step false i (x i) (y i) P
  let T := step true i (x i) (y i) P
  let D := minor w o t
  let H := Hbox w o t
  have ha : 0 < H A * H B := mul_pos (hh _) (hh _)
  have z : 1 - price w x y t < D U * D T / (H A * H B) := by
    have bd := lt.trans_le ((assembly w o hi hp).1 _ _ ne)
    by_contra! bad
    apply (not_le_of_gt bd)
    apply sub_le_sub_left
    rw [mul_comm _ (w.odds i (x i) (y i))]
    exact mul_le_mul_of_nonneg_left (le_sub_comm.mp bad) (w.bounds i ne).1.le
  have pos := (sub_nonneg.mpr (price_bounds w x y t).2).trans_lt z
  have p : 0 < D U * D T := (div_pos_iff_of_pos_right ha).mp pos
  have hu : 0 < H U := (pos_of_mul_pos_left p (D_nn w o t T)).trans_le (kernel_bound o t w U)
  have ht : 0 < H T := (pos_of_mul_pos_right p (D_nn w o t U)).trans_le (kernel_bound o t w T)
  have hh' : H U * H T ≤ H A * H B := box_le w o A B t
  have z' := z.trans_le (div_le_div_of_nonneg_left p.le (mul_pos hu ht) hh')
  have r := ratio_pair (D_nn w o t U) (D_nn w o t T) hu ht
    (kernel_bound o t w U) (kernel_bound o t w T)
  cases q
  · exact ⟨hu,z'.trans_le r.1⟩
  · exact ⟨ht,z'.trans_le r.2⟩
end Ferrers
