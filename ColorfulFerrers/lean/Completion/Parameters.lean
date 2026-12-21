import Signed.Main
import Pivot
import Repair

/-! The quantities in the statement of the article. Here S is the omitted
predicate. The available facets, successful completions and topological
tree weights are all formed before passing to the determinant model. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Stab Signed
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def available (S : Rel V) := univ.filter (fun x => ¬S x)

omit [∀ i, DecidableEq (V i)] in
theorem missing (S : Rel V) : (fun x => x ∉ available S) = S := by
  funext x; simp [available]

@[simp] theorem available_omitted (F : Finset (Point V)) :
    available (fun x => x ∉ F) = F := by ext; simp [available]

def H [∀ i, Nonempty (V i)] (p : Law V) (S : Rel V) := ridgeProduct p (available S)

def beta (p : Law V) (S : Rel V) :=
  prob p (fun x y => ¬BoxTestOn (box x y) S)

theorem beta_eq (p : Law V) (S : Rel V) : beta p S = Stab.failure p univ S := by
  unfold Stab.failure beta
  exact congrArg (prob p) (funext fun x => funext fun y => propext (failed_iff x y S).symm)

def ampleFamilies (V : I → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] :=
  (univ : Finset (Rel V)).filter BoxTest

theorem mem_families (T : Rel V) : T ∈ ampleFamilies V ↔ Ample univ T := by
  rw [ampleFamilies,mem_filter,box_test_iff,and_iff_right (mem_univ _)]

theorem families_nonempty : (ampleFamilies V).Nonempty :=
  ⟨_,(mem_families _).mpr (ample_false univ)⟩

def rho (p : Law V) (S : Rel V) : ℝ :=
  (ampleFamilies V).inf' families_nonempty (Stab.edits p S)

theorem nearest (p : Law V) (S : Rel V) :
    ∃ T, Ample univ T ∧ rho p S = Stab.edits p S T := by
  obtain ⟨T,h,e⟩ := exists_mem_eq_inf' families_nonempty (Stab.edits p S)
  exact ⟨T,(mem_families T).mp h,e⟩

theorem rho_le (p : Law V) (S T : Rel V) (h : Ample univ T) :
    rho p S ≤ Stab.edits p S T := inf'_le _ ((mem_families T).mpr h)

theorem rho_nn (p : Law V) (S : Rel V) : 0 ≤ rho p S :=
  le_inf' _ _ fun _ _ => sum_nonneg fun x _ => by split <;> [exact le_rfl;exact wt_nn p x]

theorem cost_of_sets (p : Law V) (S T : Finset (Point V)) :
    Stab.edits p (· ∈ S) (· ∈ T) = ∑ x ∈ symmDiff S T, Stab.wt p x := by
  rw [← univ_inter (symmDiff S T),← filter_mem_eq_inter,sum_filter,Stab.edits]
  exact sum_congr rfl fun x _ => by
    by_cases h : x ∈ S <;> by_cases g : x ∈ T <;> simp [mem_symmDiff,h,g]

theorem rho_zero (p : Law V) (S : Rel V) : rho p S = 0 ↔ BoxTest S := by
  rw [box_test_iff]
  constructor
  · intro h
    obtain ⟨T,a,c⟩ := nearest p S
    have e : S = T := by
      funext x
      by_contra ne
      have bad : ¬(S x ↔ T x) := fun u => ne (propext u)
      have b : Stab.wt p x ≤ Stab.edits p S T := by
        unfold Stab.edits
        refine le_trans ?_ (single_le_sum (fun y _ => ?_) (mem_univ x))
        · simp [bad]
        split <;> [exact le_rfl;exact wt_nn p y]
      exact (not_le.mpr (prod_pos fun i _ => p.pos i (x i))) (b.trans_eq (c.symm.trans h))
    exact e.symm ▸ a
  intro h
  exact le_antisymm ((rho_le p S S h).trans_eq (by simp [Stab.edits])) (rho_nn p S)

theorem beta_zero (p : Law V) (S : Rel V) : beta p S = 0 ↔ BoxTest S := by
  rw [beta_eq,box_test_iff]
  constructor
  · intro h
    apply of_boxes
    intro x y b
    have pos (z) : 0 < Stab.wt p z := prod_pos fun i _ => p.pos i _
    have low : Stab.wt p x * Stab.wt p y ≤ Stab.failure p univ S := by
      unfold Stab.failure prob
      refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun d _ =>
        mul_nonneg (mul_pos (pos a) (pos d)).le (by split <;> norm_num)) (mem_univ x))
      refine le_trans ?_ (single_le_sum (fun d _ =>
        mul_nonneg (mul_pos (pos x) (pos d)).le (by split <;> norm_num)) (mem_univ y))
      simp [b]
    exact (not_le.mpr (mul_pos (pos x) (pos y))) (low.trans_eq h)
  intro a
  unfold Stab.failure prob
  have good (x y) : ¬failed univ S x y :=
    (box_ample_iff x y S).mp ((box_test_iff S).mpr a _ (box_binary x y))
  simp only [if_neg (good _ _),mul_zero,sum_const_zero]

variable [∀ i, Nonempty (V i)] (p : Law V) (o : Point V) (S : Rel V)

theorem H_eq : H p S = density p o univ S := by rw [H,ridgeProduct_eq _ o,missing]

variable [Nontrivial I] (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ)
  (hw : ∀ i a, 0 < w i a)

def R (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
    (S : Rel V) :=
  tau e w (available S) / tau e w univ / H (normal w hw) S

theorem R_eq : R e w hw S = ratio w S / density (normal w hw) o univ S := by
  rw [R,tau_ratio,missing,H_eq _ o]

theorem R_minor : R e w hw S =
    minor (normal w hw) o univ S / Hbox (normal w hw) o univ S := by
  rw [R_eq o,ratio,bridge w hw o,Hbox_eq]

theorem equality (h : 0 < H (normal w hw) S) :
    (R e w hw S = 1 ↔ BoxTest S) ∧
    (R e w hw S = 1 ↔ rho (normal w hw) S = 0) ∧
    (R e w hw S = 1 ↔ beta (normal w hw) S = 0) := by
  rw [beta_zero,rho_zero]
  have ee := (Signed.main e w hw (available S)).2.2
  rw [missing] at ee
  change _ = H (normal w hw) S ↔ H (normal w hw) S = 0 ∨ _ at ee
  rw [or_iff_right h.ne'] at ee
  rw [R,div_eq_iff h.ne',one_mul]
  exact ⟨ee,ee,ee⟩

end Ferrers.Article
