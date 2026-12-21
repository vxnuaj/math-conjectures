import Repair.Heavy

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist

namespace Rectangles
variable {A H : Type} [Fintype A] [Fintype H]

theorem exchange_sum (w : Dist A) (f : H → A → ℝ) :
    (∑ h, w.avg (f h)) = w.avg (fun a => ∑ h, f h a) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem disjoint_mass (w : Dist A) (E : H → A → Prop) (P : A → Prop)
    (sub : ∀ h a, E h a → P a)
    (uniq : ∀ h k a, E h a → E k a → h = k) :
    (∑ h, w.mass (E h)) ≤ w.mass P := by
  unfold Dist.mass
  rw [exchange_sum]
  refine w.mono fun a => ?_
  by_cases e : ∃ h, E h a
  · obtain ⟨k,hk⟩ := e
    rw [sum_eq_single k,if_pos hk,if_pos (sub k a hk)]
    · intro h _ ne
      exact if_neg (fun hh => ne (uniq _ _ a hh hk))
    simp
  push Not at e
  simp only [e,if_false,sum_const_zero]
  split <;> norm_num

/-- Pay for two exceptional indices directly. A third large disjoint set
forms a rectangle of mass at least t² with a fixed large reference set. -/
theorem count (w : Dist A) (C : H → A → Prop) (l : H)
    (E : A × A → Prop) (uniq : ∀ h k a, C h a → C k a → h = k)
    (sub : ∀ h k, h ≠ l → k ≠ l → h ≠ k → ∀ a b, C h a → C k b → E (a,b))
    {t : ℝ} (ht : 0 < t) (U : H → Prop) (hu : ∀ h, U h → t ≤ w.mass (C h)) :
    (∑ h, if U h then (1:ℝ) else 0) ≤ 2 + (w.times w).mass E / t^2 := by
  let aux (k : H) := fun h (z : A × A) => h ≠ l ∧ h ≠ k ∧ C h z.1 ∧ C k z.2
  by_cases ex : ∃ h, h ≠ l ∧ U h
  case neg =>
    push Not at ex
    rw [sum_eq_single l]
    · have : 0 ≤ (w.times w).mass E / t^2 :=
        div_nonneg (mass_nn _ _) (sq_nonneg _)
      split <;> linarith
    · exact fun h _ hl => if_neg (ex h hl)
    simp
  obtain ⟨k,e,hk⟩ := ex
  have dm : (∑ h, (w.times w).mass (aux k h)) ≤ (w.times w).mass E := by
    apply disjoint_mass
    · rintro h ⟨a,b⟩ ⟨hl,hk',u,v⟩
      exact sub h k hl e hk' _ _ u v
    exact fun h k' z a b => uniq _ _ _ a.2.2.1 b.2.2.1
  have cost (h : H) : (if U h then (1:ℝ) else 0) ≤
      (if l = h then 1 else 0) + (if k = h then 1 else 0) +
      (w.times w).mass (aux k h) / t^2 := by
    have nn : 0 ≤ (w.times w).mass (aux k h) / t^2 :=
      div_nonneg (mass_nn _ _) (sq_nonneg _)
    by_cases hl : h = l
    · subst h; rw [if_pos rfl]; split_ifs <;> linarith
    by_cases he : h = k
    · subst h; rw [if_pos rfl]; split_ifs <;> linarith
    rw [if_neg (Ne.symm hl),if_neg (Ne.symm he),zero_add,zero_add]
    split
    · rename_i hh
      simp only [aux,hl,he,ne_eq,not_false_eq_true,true_and]
      rw [rectangle,le_div_iff₀ (pow_pos ht _),one_mul,sq]
      exact mul_le_mul (hu _ hh) (hu _ hk) ht.le (mass_nn _ _)
    exact nn
  apply (sum_le_sum (s := univ) (fun h _ => cost h)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_div]
  simpa using (show (1:ℝ)+1 + (∑ h, (w.times w).mass (aux k h)) / t^2 ≤
    2 + (w.times w).mass E / t^2 from by
      rw [one_add_one_eq_two]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right dm (sq_nonneg _)))
end Rectangles
end Ferrers.Stab
