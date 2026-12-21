import Pivot.BoxThree

open Finset Function
open scoped Classical
noncomputable section

namespace Ferrers.Stab.Pivot
open Dist
variable {V : Fin 3 → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

/-- The product law on triples is the image of the original tensor law. -/
theorem avg_coords (f : Cell (V 0) (V 1) (V 2) → ℝ) :
    (law (w 0) (w 1) (w 2)).avg f =
      (tensor w).avg (fun p => f (coords V p)) := by
  symm
  apply Fintype.sum_equiv (coords V)
  intro p
  simp [tensor,law,times,coords,Fin.prod_univ_succ]

theorem mass_coords (B : Arr (V 0) (V 1) (V 2)) :
    (law (w 0) (w 1) (w 2)).mass B =
      (tensor w).mass (fun p => B (coords V p)) :=
  avg_coords w (fun p => if B p then 1 else 0)

theorem cost_eq (P T : Rel V) :
    cost (law (w 0) (w 1) (w 2)) (array P) (array T) = distEdit w P T := by
  rw [cost,mass_coords]
  simp only [array,Equiv.symm_apply_apply,distEdit]

/-- Occupied antipodes witness failure on their own binary box. -/
theorem energy_le (P : Rel V) :
    energy (law (w 0) (w 1) (w 2)) (array P) ≤ risk w P := by
  rw [energy,avg_coords,risk,times_mass]
  apply (tensor w).mono
  intro p
  rw [mass_coords]
  apply (tensor w).mass_mono
  intro q h
  have hf := opp_failed (array P) p q h
  rwa [family_array] at hf

theorem risk_not (P : Rel V) :
    risk w (fun p => ¬ P p) = risk w P := by
  apply congrArg ((tensor w).times (tensor w)).mass
  funext p
  exact propext (failed_not_iff p.1 p.2)

theorem distEdit_not (P T : Rel V) :
    distEdit w (fun p => ¬ P p) (fun p => ¬ T p) = distEdit w P T := by
  apply congrArg (tensor w).mass
  funext p
  apply propext
  tauto

/-- Transport an array repair theorem to the original box and edit tests. -/
theorem bridge (P : Rel V) (g : Good (array P))
    (h : ∀ Q : Arr (V 0) (V 1) (V 2), Good Q → ∃ T, Good T ∧
      (∀ p q, ¬ Opp T p q) ∧ (∀ p, T p → Q p) ∧
      cost (law (w 0) (w 1) (w 2)) Q T ^ 4 ≤
        (64:ℝ)^4 * energy (law (w 0) (w 1) (w 2)) Q) :
    ∃ T : Rel V, Ample univ T ∧ (∀ p, T p → P p) ∧
      distEdit w P T ^ 4 ≤ (64:ℝ)^4 * risk w P := by
  obtain ⟨T,ht,hn,hsub,he⟩ := h (array P) g
  refine ⟨family T,ample_family T ht hn,?_,?_⟩
  · intro p hp
    simpa only [array,Equiv.symm_apply_apply] using hsub (coords V p) hp
  rw [← cost_eq,array_family]
  exact he.trans (mul_le_mul_of_nonneg_left (energy_le w P) (by norm_num))

/-- Either type of antipodal obstruction can be treated in isolation. -/
theorem bridge_signed (P : Rel V)
    (g : Good (array P) ∨ Good (fun p => ¬ array P p))
    (h : ∀ Q : Arr (V 0) (V 1) (V 2), Good Q → ∃ T, Good T ∧
      (∀ p q, ¬ Opp T p q) ∧ (∀ p, T p → Q p) ∧
      cost (law (w 0) (w 1) (w 2)) Q T ^ 4 ≤
        (64:ℝ)^4 * energy (law (w 0) (w 1) (w 2)) Q) :
    ∃ T : Rel V, Ample univ T ∧ distEdit w P T ^ 4 ≤ (64:ℝ)^4 * risk w P := by
  rcases g with g|g
  · obtain ⟨T,ht,_,he⟩ := bridge w P g h
    exact ⟨T,ht,he⟩
  obtain ⟨T,ht,_,he⟩ := bridge w (fun p => ¬ P p) g h
  refine ⟨fun p => ¬ T p,ample_not ht,?_⟩
  rw [← distEdit_not w P (fun p => ¬T p)]
  rw [risk_not] at he
  simpa only [not_not] using he

end Ferrers.Stab.Pivot
