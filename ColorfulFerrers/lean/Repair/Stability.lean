import Repair.Polynomial
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
    (w : Law V) (hw : full w)

def asDist (h : full w) (i : I) : Dist (V i) := ⟨w.p i,fun a => (w.pos i a).le,h i⟩

theorem risk_eq (h : full w) (P : Rel V) :
    risk (asDist w h) P = failure w univ P := by
  simp only [risk,Dist.mass,times,Fintype.sum_prod_type,avg,tensor,asDist,failure,prob,wt,mul_assoc]

theorem edit_eq (h : full w) (P T : Rel V) :
    distEdit (asDist w h) P T = edits w P T := by
  unfold distEdit Dist.mass Dist.avg edits
  refine sum_congr rfl fun x _ => ?_
  by_cases g : P x ↔ T x <;> simp [g,tensor,asDist,wt]

variable [∀ i, Nonempty (V i)] (z : ∀ i, V i → ℝ) (hz : ∀ i a, 0 < z i a)
omit [Fintype I] [DecidableEq I] in
theorem normal_full : full (normal z hz) := by
  intro j
  simp only [normal,← sum_div,div_self (sum_pos (fun a _ => hz j a) univ_nonempty).ne']

theorem polynomial_removal (hd : 2 ≤ Fintype.card I) (P : Rel V) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ degree (Fintype.card I) ≤
        repairCoeff (Fintype.card I) * failure (normal z hz) univ P := by
  have h := normal_full z hz
  simpa only [edit_eq,risk_eq] using
    power_repair (asDist _ h) (normal z hz).pos hd P

theorem polynomial_coeff_pos (d : ℕ) : 0 < repairCoeff d := by
  unfold repairCoeff budgetCost;positivity

theorem unconditional_removal (d : ℕ) : Removal d := by
  intro ε he
  by_cases hd : 2 ≤ d
  · refine ⟨ε ^ degree d / repairCoeff d,div_pos (pow_pos he _) (polynomial_coeff_pos d),?_⟩
    intro V _ _ _ z hz P h
    obtain ⟨T,hT,f⟩ := polynomial_removal z hz (by simpa using hd) P
    rw [Fintype.card_fin] at f
    have u := f.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ (polynomial_coeff_pos d)).mp h))
    refine ⟨T,hT,?_⟩
    by_contra! v
    exact u.not_ge (pow_le_pow_left₀ he.le v _)
  refine ⟨1,one_pos,?_⟩
  intro V _ _ _ z hz P _
  refine ⟨P,of_boxes (trivial_test ?_ P),?_⟩
  · rw [card_univ,Fintype.card_fin];omega
  simpa [edits] using he

theorem edit_stability {d : ℕ} (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {V : Fin d → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
    (o : Point V) (P : Rel V), 0 < density (normal w hw) o univ P →
      1 - ratio w P / density (normal w hw) o univ P < δ →
        ∃ T : Rel V, Ample univ T ∧ edits (normal w hw) P T < ε :=
  stability_of_removal (unconditional_removal d) ε he

variable [∀ i, DecidableEq (V i)] (o : Point V)

theorem polynomial_stability (hd : 2 ≤ Fintype.card I) (P : Rel V)
    (h : 0 < density (normal z hz) o univ P) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ degree (Fintype.card I) ≤
        repairCoeff (Fintype.card I) * ((3 * 2^(Fintype.card I-1) - 1) *
          (1 - ratio z P / density (normal z hz) o univ P)) := by
  obtain ⟨T,hT,f⟩ := polynomial_removal z hz hd P
  exact ⟨T,hT,f.trans (mul_le_mul_of_nonneg_left (random_box o z hz P h)
    (polynomial_coeff_pos _).le)⟩

theorem log_stability (hd : 2 ≤ Fintype.card I) (P : Rel V)
    (h : 0 < density (normal z hz) o univ P)
    (hr : 0 < ratio z P / density (normal z hz) o univ P) :
    ∃ T : Rel V, Ample univ T ∧
      edits (normal z hz) P T ^ degree (Fintype.card I) ≤
        repairCoeff (Fintype.card I) * ((3 * 2^(Fintype.card I-1) - 2) *
          (-Real.log (ratio z P / density (normal z hz) o univ P))) := by
  obtain ⟨T,hT,f⟩ := polynomial_removal z hz hd P
  have hp := (div_pos_iff_of_pos_right h).mp hr
  rw [ratio,bridge z hz o] at hp
  have su : Supported univ P := fun x y g => by
    rw [show x = y from funext fun j => g j (mem_univ _)]
  have u := frequency _ o (normal_full z hz) univ P su hp
  rw [deficit,← bridge z hz o,Hbox_eq,card_univ,coeff] at u
  exact ⟨T,hT,f.trans (mul_le_mul_of_nonneg_left u (polynomial_coeff_pos _).le)⟩

end Ferrers.Stab
