import Completion.Rectangles

/-! The minimum is over every nested graph on the same labeled vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def change (E D : Finset (A × B)) (a : A) (b : B) : ℝ :=
  if (a,b) ∈ symmDiff E D then 1 else 0

def rawCost (x : A → ℝ) (y : B → ℝ) (E D : Finset (A × B)) :=
  ∑ b, y b * ∑ a, x a * change E D a b

def cost (x : A → ℝ) (y : B → ℝ) (E D : Finset (A × B)) :=
  rawCost x y E D / ((∑ a, x a) * (∑ b, y b))

def targets (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :=
  (univ : Finset (Finset (A × B))).filter NestedRows

@[simp] theorem in_targets (D : Finset (A × B)) : D ∈ targets A B ↔ NestedRows D := by
  simp [targets]

theorem targets_nonempty : (targets A B).Nonempty :=
  ⟨∅,(in_targets _).mpr (by simp [NestedRows])⟩

def distance (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  (targets A B).inf' targets_nonempty (cost x y E)

def epsilon (E : Finset (A × B)) : ℝ :=
  ((targets A B).inf' targets_nonempty (fun D => (symmDiff E D).card) : ℕ) /
    ((Fintype.card A : ℝ) * Fintype.card B)

theorem distance_le (x : A → ℝ) (y : B → ℝ) (E D : Finset (A × B)) (h : NestedRows D) :
    distance x y E ≤ cost x y E D := inf'_le _ ((in_targets D).mpr h)

theorem distance_eq (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    ∃ D, NestedRows D ∧ distance x y E = cost x y E D := by
  obtain ⟨D,h,e⟩ := exists_mem_eq_inf' targets_nonempty (cost x y E)
  exact ⟨D,(in_targets _).mp h,e⟩

theorem cost_nn {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
    (E D : Finset (A × B)) : 0 ≤ cost x y E D :=
  div_nonneg (sum_nonneg fun b _ => mul_nonneg (hy b).le (sum_nonneg fun a _ =>
    mul_nonneg (hx a).le (by unfold change;split <;> norm_num)))
    (mul_nonneg (sum_nonneg fun a _ => (hx a).le) (sum_nonneg fun b _ => (hy b).le))

theorem distance_nn {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
    (E : Finset (A × B)) : 0 ≤ distance x y E :=
  le_inf' _ _ fun D _ => cost_nn hx hy E D

theorem rawCost_one (E D : Finset (A × B)) :
    rawCost (fun _ => 1) (fun _ => 1) E D = ((symmDiff E D).card : ℝ) := by
  have h := sum_boole (R := ℝ) (fun p => p ∈ symmDiff E D) univ
  rw [Fintype.sum_prod_type_right] at h
  simpa only [rawCost,change,one_mul,filter_mem_eq_inter,univ_inter] using h

theorem cost_one (E D : Finset (A × B)) :
    cost (fun _ => 1) (fun _ => 1) E D =
    ((symmDiff E D).card : ℝ) / ((Fintype.card A : ℝ)*Fintype.card B) := by
  simp [cost,rawCost_one]

theorem distance_one (E : Finset (A × B)) :
    distance (fun _ => 1) (fun _ => 1) E = epsilon E := by
  obtain ⟨D,h,e⟩ := exists_mem_eq_inf' targets_nonempty (fun D => (symmDiff E D).card)
  rw [epsilon,e,← cost_one]
  refine le_antisymm (distance_le _ _ _ _ ((in_targets D).mp h)) ?_
  refine le_inf' _ _ fun T ht => ?_
  rw [cost_one,cost_one]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  exact e.ge.trans (inf'_le _ ht)

theorem cost_compl (x : A → ℝ) (y : B → ℝ) (E D : Finset (A × B)) :
    cost x y Eᶜ Dᶜ = cost x y E D := by
  have eq : symmDiff Eᶜ Dᶜ = symmDiff E D := by
    ext; simp only [mem_symmDiff,mem_compl];tauto
  simp only [cost,rawCost,change,eq]

theorem distance_compl (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    distance x y Eᶜ = distance x y E := by
  have le (U : Finset (A × B)) : distance x y Uᶜ ≤ distance x y U := by
    obtain ⟨T,h,e⟩ := distance_eq x y U
    rw [e,← cost_compl]
    exact distance_le _ _ _ _ ((nested_compl _).mpr h)
  exact le_antisymm (le E) (by simpa using le Eᶜ)

variable {m : ℕ} {J : Type} [Fintype J] (e : Fin m ≃ A) (f : J ≃ B)
  (E D : Finset (A × B))

theorem edits_eq :
    edits (missingRows e f E) (missingRows e f D) = ((symmDiff E D).card : ℝ) := by
  rw [← rawCost_one,rawCost,← f.sum_comp,edits]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul,← e.sum_comp]
  have ct (X : Finset (Fin m)) :
      (X.card : ℝ) = ∑ i, if i ∈ X then (1:ℝ) else 0 := by
    simp
  rw [ct,ct,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases a : (e i,f j) ∈ E <;> by_cases b : (e i,f j) ∈ D <;>
    simp [change,mem_symmDiff,a,b]

theorem edits_fraction :
    edits (missingRows e f E) (missingRows e f D) / ((m:ℝ) * Fintype.card J) =
      cost (fun _ => 1) (fun _ => 1) E D := by
  rw [edits_eq,cost_one,Fintype.card_congr e.symm,Fintype.card_fin,Fintype.card_congr f.symm]

end Ferrers.Bipartite
