import Extension.Choice
import Extension.Odds
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
namespace Layer
variable {I J : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n) (w : Law (V I n)) (o : Point (V I n))

theorem weighted (h : Anti k) (hw : full w) (p : 0 < Hbox w o univ (family k)) :
    ∃ T, Ample univ T ∧ minor w o univ (family k) / Hbox w o univ (family k) ≤
      Real.exp (-(edits w (family k) T)^(Fintype.card I+1)) := by
  let v := fun j a => wt w (site k (a,j))
  have choose (j) : ∃ b d : Fin 2, b ≠ d ∧ (v j d)^2 ≤ v j 0 * v j 1 := by
    rcases le_total (v j 0) (v j 1) with le|le
    · exact ⟨1,0,one_ne_zero,by rw [sq];exact mul_le_mul_of_nonneg_left le (wt_nn w _)⟩
    exact ⟨0,1,zero_ne_one,by rw [sq];exact mul_le_mul_of_nonneg_right le (wt_nn w _)⟩
  choose b d ne cost using choose
  let g := fun j => site k (d j,j)
  have c : Law.Code g := fun i _ _ e => (Prod.mk.inj (code k h i e)).2
  refine ⟨chosen k b,choose_one k w o h p b,?_⟩
  rw [layer_formula k h w o p,choose_cost k w h b d ne]
  calc
    _ ≤ ∏ j, Real.exp (-(wt w (g j))^2) := by
      apply prod_le_prod
      · intro j _
        apply sub_nonneg.mpr
        exact prod_le_one (fun i _ => (mul_pos (w.pos _ _) (w.pos _ _)).le.trans
          (odds_bounds w i (k j i)).1) (fun i _ => (odds_bounds w i (k j i)).2)
      intro j _
      have l := prod_le_prod (s := univ) (fun i _ => (mul_pos (w.pos _ _) (w.pos _ _)).le)
        (fun i _ => (odds_bounds w i (k j i)).1)
      rw [prod_mul_distrib] at l
      have u : wt w (g j)^2 ≤ ∏ i, odds w rank i (k j i,0) (k j i,1) := (cost j).trans l
      linarith only [u,Real.add_one_le_exp (-(wt w (g j))^2)]
    _ ≤ _ := by
      rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp,neg_le_neg_iff]
      exact packing w hw g c
end Layer
end Ferrers.Stab
