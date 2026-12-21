import Covering.Selective

/-! If a row has fewer than t selected subfaces, few of its anchors
can have triggered. Charge each triggered anchor only for the clean
eligible subfaces in the row. -/
open Finset Real Classical
noncomputable section
namespace Cube.Focus
variable {I : Type} [Fintype I] [DecidableEq I]
  {V : Type} [AddCommGroup V] [DecidableEq V] [Binary V] [Fintype V]
  {d t l h b q : ℕ} [NeZero q] {p u C B : ℝ}
  {v : I → V} {E : ℕ → Label V q → Prop}
  {A P : Cell I q} {D : Finset I} {x : I → Fin q}
  {s : Label V q → Bool}

def valid (v : I → V) (D : Finset I) (E : ℕ → Label V q → Prop)
    (b : ℕ) (P : Cell I q) :=
  b ≤ level D P ∧ Clean v D P ∧ eligible v E P

def mass (v : I → V) (D : Finset I) (x : I → Fin q)
    (E : ℕ → Label V q → Prop) (l b : ℕ) :=
  ((row D x l).filter (valid v D E b)).card

def debt (v : I → V) (D : Finset I) (E : ℕ → Label V q → Prop)
    (l h b : ℕ) (p u B : ℝ) (s : Label V q → Bool) (A : Cell I q) :=
  ∑ P ∈ cont D A l, weight q D.card h b (level D P) *
      loss v D E D.card l h b p u B s P

omit [Binary V] in
lemma max_debt (hp : 0 ≤ p) (hu : 0 ≤ u) (hc : 0 ≤ C)
    (hw : ∀ j, weight q D.card h b j ≤ C) (ha : A ∈ part D x l h) :
    debt v D E l h b p u B s A ≤ C * slope p u * mass v D x E l b := by
  have nn := slope_nn hp hu
  let w (P : Cell I q) := if valid v D E b P then C*slope p u else 0
  have z : (∑ P ∈ row D x l, w P) = C*slope p u * mass v D x E l b := by
    unfold w mass
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [← z]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (cont_sub (mem_part.mp ha).1)
    (fun _ _ _ => by unfold w; split <;> positivity))
  apply sum_le_sum
  intro P hP
  have co : (0:ℝ) ≤ if picked v E D.card l h b p u B s P then 1 else 0 :=
    by split <;> norm_num
  unfold loss w
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ co) weight_nn).trans
  by_cases hi : b ≤ level D P
  · by_cases he : Clean v D P ∧ eligible v E P
    · rw [if_pos he,if_pos (show valid v D E b P from ⟨hi,he⟩)]
      exact mul_le_mul_of_nonneg_right (hw _) nn
    rw [if_neg he,mul_zero]
    split <;> positivity
  simp [weight,hi,valid]

theorem quiet_debt (hp : 0 ≤ p) (hu : 0 ≤ u) (hb : 0 ≤ B)
    (ha : A ∈ part D x l h)
    (hn : ¬picked v E D.card l h b p u B s A) :
    debt v D E l h b p u B s A ≤ B := by
  by_cases hi : Indep v (bottom A)
  · have hc : (dirs D A).card = D.card-h := by rw [dirs_card,(mem_part.mp ha).2]
    obtain ⟨e,he⟩ := enumerate hc
    apply (actual_loss s hp hu hc he ha).trans
    exact le_of_not_gt fun h' => hn (Or.inr ⟨hi,fun i =>
      ⟨actual (lower v A) v e i,mem_image_of_mem _ (mem_univ _)⟩,h'⟩)
  apply le_trans _ hb
  apply sum_nonpos
  intro P hP
  have h : ¬(Clean v D P ∧ eligible v E P) := fun x =>
    hi (x.1.1.mono ((cont_bot hP).trans sdiff_subset))
  apply mul_nonpos_of_nonneg_of_nonpos weight_nn
  rw [loss,if_neg h]
  split <;> norm_num

omit [Binary V] in
lemma debt_sum (hb : h ≤ b) :
    (size q D.card l h:ℝ) *
      (slope p u * mass v D x E l b -
       ((row D x l).filter (picked v E D.card l h b p u B s)).card) ≤
      ∑ A ∈ part D x l h, debt v D E l h b p u B s A := by
  unfold debt
  rw [incidence D x l hb]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have e : slope p u * mass v D x E l b =
      ∑ P ∈ row D x l, if valid v D E b P then slope p u else 0 := by
    unfold mass
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [e,card_filter,Nat.cast_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro P _
  by_cases hj : b ≤ level D P
  · simp [loss,hj,valid]
  simp [valid,hj]
  split <;> norm_num

theorem deficient (hp : 0 ≤ p) (hu : 0 ≤ u) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hw : ∀ j, weight q D.card h b j ≤ C) (hl : h ≤ b)
    (low : ((row D x l).filter (picked v E D.card l h b p u B s)).card < t) :
    ((size q D.card l h:ℝ) - ((t-1:ℕ):ℝ)*C) * (slope p u * mass v D x E l b) ≤
      (size q D.card l h:ℝ) * (((t-1:ℕ):ℝ) + B) := by
  let pick := picked v E D.card l h b p u B s
  let H := size q D.card l h
  let Y := C * slope p u * mass v D x E l b
  have hY : 0 ≤ Y := by have := slope_nn hp hu; unfold Y; positivity
  have few : ((part D x l h).filter pick).card ≤ t-1 := by
    apply le_trans _ (Nat.le_sub_one_of_lt low)
    exact card_le_card (fun _ he => mem_filter.mpr
      ⟨(mem_part.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩)
  have bound :
      (∑ A ∈ part D x l h, debt v D E l h b p u B s A) ≤ H*B+((t-1:ℕ):ℝ)*Y := by
    calc
      _ ≤ ∑ A ∈ part D x l h, (B + if pick A then Y else 0) := by
        apply sum_le_sum
        intro A hA
        split
        · exact (max_debt hp hu hc hw hA).trans (le_add_of_nonneg_left hb)
        next hn => rw [add_zero]; exact quiet_debt hp hu hb hA hn
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,part_card,← sum_filter,sum_const,nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) hY)
  have z := (debt_sum hl).trans bound
  have w : (((row D x l).filter pick).card:ℝ) ≤ ((t-1:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt low)
  have z' := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) H)
  unfold H Y at *
  unfold pick at z'
  linarith

end Cube.Focus
