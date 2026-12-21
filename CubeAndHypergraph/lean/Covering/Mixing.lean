import Covering.Examples

/-! A finite obstruction to choosing a single best profile in every factor. -/
open Finset Real
noncomputable section
namespace Covers.Product
variable {n : ℕ} {W : Type} [DecidableEq W] (T : Fin n → Finset W)
def pairScore (s : ℝ) (f g : W → W) :=
  ∑ i, ∑ j, min s (((counts T f i : ℝ) * counts T g j)⁻¹)

lemma pair_table (s : ℝ) (f g : W → W) :
    pairScore T s f g = ((table T f).map fun u : ℕ =>
      ((table T g).map fun v : ℕ => min s (((u:ℝ) * v)⁻¹)).sum).sum := by
  unfold pairScore
  simp only [table,List.map_ofFn,List.sum_ofFn,Function.comp_def]

lemma pair_mono (s : ℝ) {f f' g g' : W → W} (hf : refines f f') (hg : refines g g') :
    pairScore T s f' g' ≤ pairScore T s f g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply min_le_min le_rfl
  have h : 0 < (counts T f i : ℝ) * counts T g j :=
    mul_pos (by exact_mod_cast counts_pos T _ _) (by exact_mod_cast counts_pos T _ _)
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le h
  gcongr
  · exact counts_mono T hf i
  · exact counts_mono T hg j

lemma pair_tensor (s : ℝ) (f : Fin 2 → W → W) :
    tensor (factors T 2) s f = pairScore T s (f 0) (f 1) := by
  rw [tensor,Cap.score_eq,pairScore,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
  intro e
  rw [Cap.share,fiber_prod,Fin.prod_univ_two,Nat.cast_mul]
  rfl

namespace Mixing

theorem values :
    pairScore G (1/4) a a = 59/4 ∧ pairScore G (1/4) a b = 58/4 ∧
    pairScore G (1/4) b a = 58/4 ∧ pairScore G (1/4) b b = 64/4 := by
  simp only [pair_table,first,second]
  norm_num [min_def]

theorem strict_mixing :
    L (factors G 2) (1/4) = 58/4 ∧
    ∀ f, proper G f → 59/4 ≤ tensor (factors G 2) (1/4) (fun _ => f) := by
  obtain ⟨haa,hab,hba,hbb⟩ := values
  obtain ⟨ha,hb,hh⟩ := reduction
  constructor
  · apply le_antisymm
    · have hv : valid (factors G 2) ![a,b] := by
        intro i
        fin_cases i
        · exact ha
        · exact hb
      exact ((optimizer _ _).2 _ hv).trans_eq ((pair_tensor G ..).trans hab)
    rw [L,pair_tensor]
    have hv := (optimizer (factors G 2) (1/4)).1
    rcases hh _ (hv 0) with hu|hu <;> rcases hh _ (hv 1) with hv'|hv' <;>
      apply le_trans _ (pair_mono G _ hu hv') <;> linarith
  intro f hf
  rw [pair_tensor]
  rcases hh f hf with hu|hu <;> apply le_trans _ (pair_mono G _ hu hu) <;> linarith

end Mixing
end Covers.Product
