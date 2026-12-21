import Pivot.Bridge
import Pivot.Isometry
import Pivot.Repair

/-! Fourth-power removal for isometric sets and the corresponding tree inequalities. -/

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {V : Fin 3 → Type} [∀ i, Fintype (V i)]

/-- Every isometric family in a three-factor Hamming graph has a nearby ample superset. -/
theorem enlarge (w : ∀ i, Dist (V i)) (hw : ∀ i a, 0 < (w i).p a)
    (A : Rel V) (g : IsometricSet (array A)) :
    ∃ U : Rel V, Ample univ U ∧ (∀ p, A p → U p) ∧
      distEdit w A U ^ 4 ≤ (64:ℝ)^4 * risk w A := by
  have h : Good (array (fun p => ¬ A p)) := by
    apply (good_iff_isometric _).mpr
    simp only [array,not_not]
    exact g
  obtain ⟨T,ht,sub,b⟩ := bridge w _ h
    (one_sided _ _ _ (hw 0) (hw 1) (hw 2))
  refine ⟨fun p => ¬ T p,ample_not ht,fun p ha hT => sub p hT ha,?_⟩
  rw [← distEdit_not w A (fun p => ¬ T p)]
  rw [risk_not] at b
  simpa only [not_not] using b

variable [∀ i, Nonempty (V i)] (z : ∀ i, V i → ℝ) (hz : ∀ i a, 0 < z i a)

def eitherSide (P : Rel V) :=
  IsometricSet (array P) ∨ IsometricSet (fun p => ¬ array P p)

/-- Removal has no hypothesis on the density or determinant. -/
theorem isometric_removal (P : Rel V) (g : eitherSide P) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ 4 ≤ (64:ℝ)^4 * failure (normal z hz) univ P := by
  have e : Good (array P) ∨ Good (fun p => ¬ array P p) := by
    rcases g with g|g
    · right
      simpa only [good_iff_isometric,not_not] using g
    · exact .inl ((good_iff_isometric _).mpr g)
  let w := asDist _ (normal_full z hz)
  have hw : ∀ i a, 0 < (w i).p a := (normal z hz).pos
  simpa only [w,edit_eq,risk_eq] using
    bridge_signed w P e (one_sided _ _ _ (hw 0) (hw 1) (hw 2))

variable [∀ i, DecidableEq (V i)]

/-- One ample target works in both tree-deficit estimates. -/
theorem isometric_stability (o : Point V) (P : Rel V) (g : eitherSide P)
    (h : 0 < density (normal z hz) o univ P) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ 4 ≤
        11 * (64:ℝ)^4 * (1 - ratio z P / density (normal z hz) o univ P) ∧
      (0 < ratio z P / density (normal z hz) o univ P →
        edits (normal z hz) P T ^ 4 ≤
          10 * (64:ℝ)^4 * (-Real.log (ratio z P / density (normal z hz) o univ P))) := by
  obtain ⟨T,hT,f⟩ := isometric_removal z hz P g
  have b := random_box o z hz P h
  norm_num at b
  refine ⟨T,hT, f.trans ?_, fun hr => f.trans ?_⟩
  · rw [mul_comm (11:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left b (by norm_num)
  have hp := (div_pos_iff_of_pos_right h).mp hr
  rw [ratio,Ferrers.bridge z hz o] at hp
  have su : Supported univ P := fun x y g => by
    rw [show x = y from funext fun j => g j (mem_univ _)]
  have u := frequency _ o (normal_full z hz) univ P su hp
  rw [deficit,← Ferrers.bridge z hz o,Hbox_eq,card_univ,coeff] at u
  norm_num at u
  rw [mul_comm (10:ℝ),mul_assoc,mul_neg (10:ℝ)]
  exact mul_le_mul_of_nonneg_left u (by norm_num)

end Ferrers.Stab.Pivot
