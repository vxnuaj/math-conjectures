import Compression.Counting

/-! A two-axis lower bound for interpolation with a common set of labels. -/

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Compression

def stair (n : ℕ) : Rel (Shape 0 n) := fun x =>
  let a : Label 0 n := x none
  let b : Side 0 n := x (some none)
  b.val ≤ 2*a.1.val

theorem stair_ample (n : ℕ) : Ample univ (stair n) := by
  apply ample_of_tail
  intro a b c h hc
  exact le_trans (show (b none).val ≤ (c none).val from h _) hc

/-- Each omitted row has its own boundary pair. All sampled rows have the
same bit on that pair, so even a nonmonotone predictor would err there. -/
theorem stair_cost {n : ℕ} (hn : 0 < n) (A : Finset (Label 0 n))
    (F : Label 0 n → (Label 0 n → Prop) → Prop) (ha : A.card ≤ n/2)
    (hF : uses (V := Shape 0 n) none A F) :
    1 / (4 * (n:ℝ)) ≤ discrepancy (stair n) (extend none F (stair n)) := by
  let Q := extend (V := Shape 0 n) none F (stair n)
  have err (a : Label 0 n) (h : a ∉ A) :
      ∃ g : (↥({0} : Finset ℕ)) ↪ Tail 0 n, ∀ b,
        ¬(stair n (pack a (g b)) ↔ Q (pack a (g b))) := by
    let L : Tail 0 n := fun _ => ⟨2*a.1.val, by have := a.1.isLt; omega⟩
    let R : Tail 0 n := fun _ => ⟨2*a.1.val+1, by have := a.1.isLt; omega⟩
    have eq : Q (pack a L) ↔ Q (pack a R) := by
      simp only [Q,extend,pack_none,update_pack]
      apply hF.2
      intro b hb
      have ne : b.1.val ≠ a.1.val := by
        intro e
        haveI : Subsingleton (Fin (n^0)) := by rw [pow_zero]; infer_instance
        have e' : b = a := Prod.ext (Fin.ext e) (Subsingleton.elim _ _)
        exact h (e' ▸ hb)
      change 2*a.1.val ≤ 2*b.1.val ↔ 2*a.1.val+1 ≤ 2*b.1.val
      omega
    have lo : stair n (pack a L) := le_rfl (a := 2*a.1.val)
    have hi : ¬stair n (pack a R) := Nat.not_succ_le_self (2*a.1.val)
    have ex : ∃ y : Tail 0 n, ¬(stair n (pack a y) ↔ Q (pack a y)) := by
      by_contra! good
      exact hi ((good R).mpr (eq.mp ((good L).mp lo)))
    obtain ⟨y,hy⟩ := ex
    exact ⟨⟨fun _ => y,fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => hy⟩
  have bound := count_errors hn (stair n) Q A (by simpa using ha) {0} err
  norm_num [Q] at bound
  convert bound using 2
  ring

theorem stair_power (a C : ℝ) (ha : 1 < a) (hC : 0 < C) (M₀ : ℕ) :
    ∃ M : ℕ, M₀ < M ∧
      let n := 2*M+2
      ∃ P : Rel (Shape 0 n), Ample univ P ∧
        ∀ (A : Finset (Label 0 n)) (F : Label 0 n → (Label 0 n → Prop) → Prop),
          A.card ≤ M → uses (V := Shape 0 n) none A F →
          C/(M:ℝ)^a < discrepancy P (extend none F P) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (Real.log (16*C) / (a-1)))
  let M := M₀+k+1
  let n := 2*M+2
  have hm : M₀ < M := by unfold M; omega
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hm)
  have hn : 0 < n := by unfold n; omega
  have hlt : 16*C*M < (M:ℝ)^a := by
    have hlog := (Real.lt_log_iff_exp_lt hp).mpr
      (hk.trans_le (Nat.cast_le.mpr (show k ≤ M by unfold M; omega)))
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) hp.ne', Real.log_rpow hp]
    linarith [(div_lt_iff₀ (sub_pos.mpr ha)).mp hlog]
  refine ⟨M,hm,stair n,stair_ample n,fun A F hA hF => ?_⟩
  apply lt_of_lt_of_le _ (stair_cost hn A F (by unfold n;omega) hF)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have hnm : (n:ℝ) ≤ 4*M := by exact_mod_cast (show n ≤ 4*M by unfold n;omega)
  nlinarith [mul_le_mul_of_nonneg_left hnm hC.le]

end Ferrers.Stab.Compression
