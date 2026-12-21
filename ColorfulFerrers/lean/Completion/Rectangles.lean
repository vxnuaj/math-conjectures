import Completion.Relabel

/-! Count each checkerboard once. The auxiliary ordering of the columns
drops out on counting both orientations. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Bipartite
variable {A B : Type} [Fintype A] [Fintype B]

def exclusiveRows (E : Finset (A × B)) (b d : B) :=
  univ.filter (fun a => (a,b) ∉ E ∧ (a,d) ∈ E)

/-- For an unordered column pair the two exclusive row sets are disjoint.
Each choice of one row from each gives one checkerboard. -/
def checkerboards (E : Finset (A × B)) : ℕ :=
  ∑ b, ∑ d, if Fintype.equivFin B b < Fintype.equivFin B d then
    (exclusiveRows E b d).card * (exclusiveRows E d b).card else 0

def checkMass (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  ∑ b, ∑ d, if Fintype.equivFin B b < Fintype.equivFin B d then
    y b * y d * ((∑ a ∈ exclusiveRows E b d, x a) * ∑ c ∈ exclusiveRows E d b, x c) else 0

def checkDensity (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) : ℝ :=
  checkMass x y E / ((∑ a, x a)^2 * (∑ b, y b)^2)

def fraction (E : Finset (A × B)) : ℝ :=
  checkerboards E / ((Fintype.card A : ℝ)^2 * (Fintype.card B : ℝ)^2)

omit [Fintype B] in
theorem rectangle_iff (E : Finset (A × B)) (a c : A) (b d : B) :
    a ∈ exclusiveRows E b d ∧ c ∈ exclusiveRows E d b ↔ Rectangle E a c b d := by
  simp only [exclusiveRows,mem_filter,mem_univ,true_and,Rectangle]
  tauto

omit [Fintype A] [Fintype B] in
theorem Rectangle.distinct {E : Finset (A × B)} {a c : A} {b d : B} (h : Rectangle E a c b d) :
    a ≠ c ∧ b ≠ d := by
  exact ⟨fun eq => h.1 (eq ▸ h.2.1),fun eq => h.1 (eq ▸ h.2.2.2)⟩

theorem checkMass_one (E : Finset (A × B)) :
    checkMass (fun _ => 1) (fun _ => 1) E = (checkerboards E : ℝ) := by
  simp [checkMass,checkerboards,Nat.cast_ite]

theorem density_one (E : Finset (A × B)) :
    checkDensity (fun _ => 1) (fun _ => 1) E = fraction E := by
  simp [checkDensity,fraction,checkMass_one]

theorem twice (x : A → ℝ) (y : B → ℝ) (E : Finset (A × B)) :
    2 * checkMass x y E =
    ∑ b, ∑ d, y b * y d *
      ((∑ a ∈ exclusiveRows E b d, x a) * ∑ c ∈ exclusiveRows E d b, x c) := by
  rw [two_mul]
  unfold checkMass
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rcases lt_trichotomy (Fintype.equivFin B b) (Fintype.equivFin B d) with h|h|h
  · simp [h,h.not_gt]
  · obtain rfl := (Fintype.equivFin B).injective h
    simp [exclusiveRows]
  simp only [if_pos h,if_neg h.not_gt,zero_add]
  ring

theorem check_compl [DecidableEq A] [DecidableEq B] (x : A → ℝ) (y : B → ℝ)
    (E : Finset (A × B)) : checkMass x y Eᶜ = checkMass x y E := by
  have h (b d) : exclusiveRows Eᶜ b d = exclusiveRows E d b := by
    ext; simp [exclusiveRows,and_comm]
  simp only [checkMass,h,mul_comm]

theorem checkerboards_compl [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    checkerboards Eᶜ = checkerboards E := by
  apply Nat.cast_injective (R := ℝ)
  rw [← checkMass_one,← checkMass_one,check_compl]

theorem check_positive {x : A → ℝ} {y : B → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ b, 0 < y b)
    {E : Finset (A × B)} (bad : ¬NestedRows E) : 0 < checkMass x y E := by
  rw [rows_iff] at bad
  push Not at bad
  obtain ⟨a,c,b,d,h⟩ := bad
  obtain ⟨ha,hc⟩ := (rectangle_iff E a c b d).mpr h
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 2)
  rw [twice]
  have nn (b d) : 0 ≤ ∑ a ∈ exclusiveRows E b d, x a :=
    sum_nonneg fun a _ => (hx a).le
  refine sum_pos' (fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_pos (hy i) (hy j)).le (mul_nonneg (nn i j) (nn j i))) ⟨b,mem_univ _,?_⟩
  exact sum_pos' (fun j _ => mul_nonneg (mul_pos (hy b) (hy j)).le (mul_nonneg (nn b j) (nn j b)))
    ⟨d,mem_univ _,mul_pos (mul_pos (hy b) (hy d)) (mul_pos
      (sum_pos (fun a _ => hx a) ⟨a,ha⟩) (sum_pos (fun a _ => hx a) ⟨c,hc⟩))⟩

variable {m : ℕ} {J : Type} [Fintype J] (e : Fin m ≃ A) (f : J ≃ B) (E : Finset (A × B))

omit [Fintype B] [Fintype J] in
theorem directed_rows (b d : J) :
    (missingRows e f E b \ missingRows e f E d).card = (exclusiveRows E (f b) (f d)).card := by
  refine card_bij (fun i _ => e i) (fun i h => by simpa [exclusiveRows] using h)
    (fun _ _ _ _ eq => e.injective eq) ?_
  intro a ha
  exact ⟨e.symm a,by simpa [exclusiveRows] using ha,e.apply_symm_apply a⟩

theorem checker_count :
    crossings (missingRows e f E) = (checkerboards E : ℝ) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← crossing_flip,← checkMass_one,twice,← f.sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [← f.sum_comp]
  simp only [directed_rows,sum_const,nsmul_eq_mul,mul_one,one_mul]

theorem eta_eq : eta (missingRows e f E) = fraction E := by
  rw [eta,fraction,checker_count,Fintype.card_congr e.symm,Fintype.card_fin,Fintype.card_congr f.symm]

end Ferrers.Bipartite
