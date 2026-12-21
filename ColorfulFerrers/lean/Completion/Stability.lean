import Completion.Parameters
import Completion.Iteration

/-! Stability in the notation of the article. The estimate for the edit
distance is independent of the line product, even when every face is omitted. -/
open Finset
open scoped Classical
noncomputable section
namespace Ferrers.Article
open Stab Signed

theorem power_id (r : ℕ) : degree r = 2*r*(r-1) := by unfold degree; ring

theorem budget_id (r : ℕ) : budgetCost r = 3*r*((r:ℝ)+1) := by unfold budgetCost; ring

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (S : Rel V)

theorem adaptive (J : Finset I) (hJ : 2 ≤ J.card) (k : ℕ) (hk : 1 ≤ k)
    (hout : ∀ x : Point V, 1 / (k:ℝ) ≤ ∏ i ∈ univ \ J, (normal w hw).p i (x i)) :
    let r := J.card
    (rho (normal w hw) S / (3*r*((r:ℝ)+1)+1))^(2*r*(r-1)) ≤
      2^r * (k:ℝ)^(2*r+2) * beta (normal w hw) S := by
  have ho : outside w hw J k := fun x => by
    rw [mul_comm];exact (div_le_iff₀ (by positivity)).mp (hout x)
  obtain ⟨T,h,b⟩ := restricted_removal w hw J hJ k hk ho S
  have u := (pow_le_pow_left₀ (rho_nn _ _) (rho_le _ _ _ h) _).trans b
  dsimp only
  rw [div_pow,div_le_iff₀ (by positivity),beta_eq]
  rw [repairCoeff,power_id,budget_id,show 2*(J.card+1)=2*J.card+2 by omega] at u
  exact u.trans_eq (by ring)

theorem bounded (J : Finset I) (hJ : J.card = 2)
    (hu : ∀ i ∉ J, ∀ a, (normal w hw).p i a = (Fintype.card (V i) : ℝ)⁻¹) :
    rho (normal w hw) S ^ 4 ≤ 4 * 19^4 * ((∏ i ∈ univ \ J, Fintype.card (V i) : ℕ):ℝ)^6 *
      beta (normal w hw) S := by
  rw [beta_eq]
  obtain ⟨T,a,b⟩ := two_free w hw J hJ hu S
  exact (pow_le_pow_left₀ (rho_nn _ _) (rho_le _ _ _ a) 4).trans b

/-- The small-risk threshold produces a full history of selected samples. -/
theorem scale (J : Finset I) (hJ : 2 ≤ J.card) (k : ℕ) (hk : 1 ≤ k)
    (hout : ∀ x : Point V, 1 / (k:ℝ) ≤ ∏ i ∈ univ \ J, (normal w hw).p i (x i))
    (K : ℕ) (hK : 0 < K)
    (small : 2^J.card * (k:ℝ)^(2*J.card+2) * (K:ℝ)^(2*J.card*(J.card-1)) *
      beta (normal w hw) S < 1) :
    let p := normal w hw
    ∃ (v : ∀ i, Stab.Dist (V i)) (T : Rel V),
      History (asDist _ (normal_full w hw)) J S
        (Nat.mul_pos hk (pow_pos hK (J.card-1))) J.card ∅ v T ∧
      BoxTest T ∧ Stab.edits p S T ≤ 3*J.card*((J.card:ℝ)+1)/K ∧
      rho p S ≤ 3*J.card*((J.card:ℝ)+1)/K := by
  let u := asDist _ (normal_full w hw)
  have g : grain u J k := fun x _ => by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < k)).mp (hout x)
  rw [beta_eq] at small
  have r : 2^J.card * (K:ℝ)^degree J.card * scaledRisk J.card k (risk u S) < 1 := by
    rw [power_id,scaledRisk,show 2*(J.card+1)=2*J.card+2 by omega,
      show risk u S = _ from risk_eq _ (normal_full w hw) S]
    exact lt_of_eq_of_lt (by ring) small
  obtain ⟨v,T,h,a,b⟩ := history_repair u (normal w hw).pos J hJ k hk g K hK S r
  rw [budget_id,show distEdit u S T = _ from edit_eq _ (normal_full w hw) S T] at b
  exact ⟨v,T,h,(box_test_iff _).mpr a,b,(rho_le _ _ _ a).trans b⟩

variable [Nontrivial I] (e : I ≃ Fin (Fintype.card I))

theorem probabilities (h : 0 < H (normal w hw) S) :
    let C := (3:ℝ) * 2^(Fintype.card I-1) - 2
    let b := beta (normal w hw) S
    b ≤ (C+1)*(1-R e w hw S) ∧ (0 < R e w hw S → b ≤ C*(-Real.log (R e w hw S))) := by
  let o := Classical.arbitrary (Point V)
  rw [H_eq _ o] at h
  dsimp only
  rw [beta_eq,R_eq o,show (3:ℝ)*2^(Fintype.card I-1)-2+1 = 3*2^(Fintype.card I-1)-1 by ring]
  refine ⟨random_box o w hw S h,?_⟩
  intro hR
  have hp := (div_pos_iff_of_pos_right h).mp hR
  rw [ratio,bridge w hw o] at hp
  have su : Supported univ S := fun x y z => by
    rw [show x = y from funext fun i => z i (mem_univ _)]
  have b := frequency _ o (normal_full w hw) univ S su hp
  rw [deficit,← bridge w hw o,Hbox_eq,card_univ,coeff] at b
  exact b

/-- Theorem 1.3, with separate domains for the three inequalities. -/
theorem stability :
    let d := Fintype.card I
    let C := (3:ℝ) * 2^(d-1) - 2
    let p := normal w hw
    (rho p S / (3*d*((d:ℝ)+1)+1))^(2*d*(d-1)) ≤ 2^d * beta p S ∧
    (0 < H p S → beta p S ≤ (C+1)*(1-R e w hw S) ∧
      (0 < R e w hw S → beta p S ≤ C*(-Real.log (R e w hw S)))) := by
  refine ⟨?_,probabilities w hw S e⟩
  have hJ : 2 ≤ (univ : Finset I).card := by rw [card_univ];exact Fintype.one_lt_card
  simpa only [card_univ,Nat.cast_one,one_pow,mul_one] using
    adaptive w hw S univ hJ 1 le_rfl (by simp)

def constant (d : ℕ) := 1 / (repairCoeff d * (coeff d + 1))

theorem constant_pos (d : ℕ) : 0 < constant d :=
  one_div_pos.mpr (mul_pos (polynomial_coeff_pos d) (by linarith [coeff_nn d]))

theorem dimension_bound (h : 0 < H (normal w hw) S) :
    let d := Fintype.card I
    constant d * rho (normal w hw) S ^ (2*d*(d-1)) ≤ 1 - R e w hw S := by
  obtain ⟨T,a,b⟩ := polynomial_removal w hw Fintype.one_lt_card S
  have l := (probabilities w hw S e h).1
  rw [beta_eq] at l
  have v := (pow_le_pow_left₀ (rho_nn _ _) (rho_le _ _ _ a) _).trans b
  have z := v.trans (mul_le_mul_of_nonneg_left l (polynomial_coeff_pos _).le)
  dsimp only
  rw [constant,one_div,inv_mul_le_iff₀ (mul_pos (polynomial_coeff_pos _)
    (show 0 < coeff (Fintype.card I)+1 by linarith [coeff_nn (Fintype.card I)])),
    mul_assoc (repairCoeff _),← power_id]
  exact z

end Ferrers.Article
