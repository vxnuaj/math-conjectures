import Extension.Layer
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
namespace Layer
variable {I J : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n) (w : Law (V I n)) (o : Point (V I n))

omit [Fintype I] [DecidableEq I] [Nontrivial I] in
theorem odds_bounds (i : I) (u : Fin n) :
    w.p i (u,0) * w.p i (u,1) ≤ odds w rank i (u,0) (u,1) ∧
    odds w rank i (u,0) (u,1) ≤ 1 := by
  let a : V I n i := (u,0)
  let b : V I n i := (u,1)
  have ne : a ≠ b := by simp [a,b]
  have lo : w.p i a + w.p i b ≤ residual w rank i a := by
    rw [residual,le_sub_iff_add_le,← (sum_ite_eq' univ a (w.p i)).trans (if_pos (mem_univ _)),
      ← (sum_ite_eq' univ b (w.p i)).trans (if_pos (mem_univ _)),← sum_add_distrib,
      ← sum_add_distrib]
    apply le_trans _ (w.total i)
    refine sum_le_sum fun x _ => ?_
    by_cases ha : x = a
    · subst x;simp [ne]
    by_cases hb : x = b
    · subst x;simp [Ne.symm ne,show rank i b = rank i a from rfl]
    simp only [if_neg ha,if_neg hb,zero_add]
    split <;> [exact le_rfl; exact (w.pos _ _).le]
  have hi : residual w rank i a ≤ 1 := sub_le_self _ (sum_nonneg fun _ _ => by
    split <;> [exact (w.pos _ _).le; exact le_rfl])
  have ha := w.pos i a
  have hb := w.pos i b
  let c := residual w rank i a
  have pa : 0 < c - w.p i a := by unfold c; linarith
  have pb : 0 < c - w.p i b := by unfold c; linarith
  have hd := mul_pos pa pb
  have le : (c - w.p i a)*(c - w.p i b) ≤ 1 := by
    unfold c at *
    exact mul_le_one₀ (by linarith) pb.le (by linarith)
  change w.p i a*w.p i b ≤ w.p i a*w.p i b/((c-w.p i a)*(c-w.p i b)) ∧ w.p i a*w.p i b/((c-w.p i a)*(c-w.p i b)) ≤ 1
  exact ⟨(le_div_iff₀ hd).mpr (mul_le_of_le_one_right (mul_pos ha hb).le le),
    (div_le_one hd).mpr (by unfold c;nlinarith [mul_nonneg (sub_nonneg.mpr lo) (tail_pos w rank i a).le])⟩
end Layer
end Ferrers.Stab
