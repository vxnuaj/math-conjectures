import Repair.Stability
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (z : ∀ i, V i → ℝ) (hz : ∀ i a, 0 < z i a)

def outside (D : Finset I) (Z : ℕ) :=
  ∀ x : Point V, 1 ≤ (Z:ℝ) * ∏ i ∈ univ \ D, (normal z hz).p i (x i)

theorem restricted_removal (D : Finset I) (hd : 2 ≤ D.card) (Z : ℕ) (hZ : 0 < Z)
    (hg : outside z hz D Z) (P : Rel V) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ degree D.card ≤
        repairCoeff D.card * (Z:ℝ)^(2*(D.card+1)) * failure (normal z hz) univ P := by
  have h := normal_full z hz
  have g : grain (asDist _ h) D Z := fun x _ => hg x
  simpa only [edit_eq,risk_eq,scaledRisk,mul_assoc] using
    adaptive_repair _ (normal z hz).pos D hd Z hZ g P

theorem outside_uniform (D : Finset I)
    (hu : ∀ i ∉ D, ∀ a, (normal z hz).p i a = (Fintype.card (V i) : ℝ)⁻¹) :
    outside z hz D (∏ i ∈ univ \ D, Fintype.card (V i)) := by
  intro x
  rw [Nat.cast_prod,← prod_mul_distrib]
  apply le_of_eq; symm; apply prod_eq_one
  intro i hi
  have pos : 0 < (Fintype.card (V i) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hu i (mem_sdiff.mp hi).2,mul_inv_cancel₀ pos.ne']

theorem two_free (D : Finset I) (hd : D.card = 2)
    (hu : ∀ i ∉ D, ∀ a, (normal z hz).p i a = (Fintype.card (V i) : ℝ)⁻¹)
    (P : Rel V) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ 4 ≤
        4 * 19^4 * ((∏ i ∈ univ \ D, Fintype.card (V i) : ℕ):ℝ)^6 *
        failure (normal z hz) univ P := by
  have g := restricted_removal z hz D hd.ge _ (prod_pos (fun _ _ => Fintype.card_pos))
    (outside_uniform z hz D hu) P
  norm_num [hd,repairCoeff,budgetCost,degree] at g ⊢
  exact g

variable [∀ i, DecidableEq (V i)] (o : Point V)

theorem restricted_stability (D : Finset I) (hd : 2 ≤ D.card) (Z : ℕ) (hZ : 0 < Z)
    (hg : outside z hz D Z) (P : Rel V) (h : 0 < density (normal z hz) o univ P) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ degree D.card ≤
        repairCoeff D.card * (Z:ℝ)^(2*(D.card+1)) *
          ((3 * 2^(Fintype.card I-1) - 1) *
          (1 - ratio z P / density (normal z hz) o univ P)) ∧
      (0 < ratio z P / density (normal z hz) o univ P →
      edits (normal z hz) P T ^ degree D.card ≤
        repairCoeff D.card * (Z:ℝ)^(2*(D.card+1)) *
          ((3 * 2^(Fintype.card I-1) - 2) *
          (-Real.log (ratio z P / density (normal z hz) o univ P)))) := by
  obtain ⟨T,hT,f⟩ := restricted_removal z hz D hd Z hZ hg P
  have nn : 0 ≤ repairCoeff D.card * (Z:ℝ)^(2*(D.card+1)) :=
    mul_nonneg (polynomial_coeff_pos _).le (by positivity)
  refine ⟨T,hT,f.trans (mul_le_mul_of_nonneg_left (random_box o z hz P h) nn),?_⟩
  intro hr
  have hp := (div_pos_iff_of_pos_right h).mp hr
  rw [ratio,bridge z hz o] at hp
  have su : Supported univ P := fun x y g => by
    rw [show x = y from funext fun j => g j (mem_univ _)]
  have u := frequency _ o (normal_full z hz) univ P su hp
  rw [deficit,← bridge z hz o,Hbox_eq,card_univ,coeff] at u
  exact f.trans (mul_le_mul_of_nonneg_left u nn)

end Ferrers.Stab
