import Ferrers.Witness
import Ferrers.Cube
import Ferrers.Delete
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem kernel_classification (P : Rel V) :
    minor w o univ P ≤ Hbox w o univ P ∧
    (minor w o univ P = Hbox w o univ P ↔ Hbox w o univ P = 0 ∨ Ample univ P) := by
  have le := kernel_bound o univ w P
  refine ⟨le,?_⟩
  by_cases z : Hbox w o univ P = 0
  · exact iff_of_true (le.antisymm (z.le.trans (D_nn w o univ P))) (Or.inl z)
  have hp := (H_nn w o univ P).lt_of_ne (Ne.symm z)
  obtain ⟨g,hg⟩ := rates_exist w
  have supp : Supported univ P := fun x y h => by
    rw [show x = y from funext fun i => h i (mem_univ _)]
  rcases from_slices _ _ _ (all_slices w o g hg) (fun i => (hg i).1) _ _ supp hp with
    ⟨good,e⟩|⟨bad,h⟩
  · exact iff_of_true e (Or.inr good)
  have lt := (div_lt_one hp).mp (h.trans_lt (sub_lt_self _ (prod_pos fun i _ => (hg i).1)))
  exact iff_of_false lt.ne (not_or.mpr ⟨z,bad⟩)

omit [Fintype I] [DecidableEq I] in
theorem diagonal_pair (s : Finset I) {n : ℕ} (x : Fin (n+2) → Point V) :
    (w.gram s x).det ≤
    (1 - ∏ i ∈ s, w.corr i (x ⟨n,by omega⟩ i) (x ⟨n+1,by omega⟩ i)) * w.diagProd s x := by
  induction n with
  | zero => exact (w.two s x).le
  | succ n ih =>
    refine (peel _ (w.gram_psd s x)).trans ?_
    have h := mul_le_mul_of_nonneg_left (ih (x ∘ Fin.succ))
      ((w.gram_psd s x).diag_nonneg (i := 0))
    refine h.trans_eq ?_
    rw [Law.diagonal,Law.diagProd,Law.diagProd,Fin.prod_univ_succ (n := n+2)]
    exact mul_left_comm _ _ _
end Ferrers
