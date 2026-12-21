import Covering.Cost
import Covering.Shift

/-! A finite criterion, with all constants explicit. -/
open Finset Classical Real
noncomputable section
namespace Cube

variable {q d l t h b L e : ℕ} [NeZero q] {p y C u r : ℝ}

theorem repair (I : Type) [Fintype I] [DecidableEq I]
    (he : Enough q d l t h b p y)
    (hp : p ≤ 1) (hc : 0 < C) (hw : ∀ j, weight q d h b j ≤ C) (hu : 0 ≤ u)
    (hL : 0 < L) (hf : 2^tests q d h L e * failBound u y p C (tail q d l b) ≤ r) :
    affordable I q d l t ((1 + (d:ℝ)/L)*(p + 1/2^e + r)) := by
  have hp' := he.2.2.2.2.1
  have hr : 0 ≤ r := le_trans (by unfold failBound; positivity) hf
  apply shift hL (by positivity)
  intro k
  let S := band I q d l L k
  let R := k + d + e
  obtain ⟨v,hv⟩ := choose_vectors S e R
    (fun A hA => Nat.add_le_add_right (mem_filter.mp hA).2.2 _)
  have hd : ∀ A ∈ S, R ≤ (bottom A).card + (L+d) + e := by
    intro A hA
    have h := (mem_filter.mp hA).2.1
    unfold R; omega
  obtain ⟨s,hs⟩ := choose_labels v S hd ⟨hp',hp⟩ hc hw hu he.2.2.1 he.2.2.2.1 y hf
  refine ⟨S.filter (picked v d l h b p y s),filter_subset ..,?_,?_⟩
  · apply hs.trans
    change _ ≤ _ * (S.card:ℝ)
    linarith
  intro D hD x h1 h2
  subst d
  apply (local_cover v s D x he).trans
  apply card_le_card
  intro A ha
  obtain ⟨ha,hA⟩ := mem_filter.mp ha
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨band_sub h1 h2 ha,hA⟩,ha⟩

omit [NeZero q] in
lemma fail_le (c : ℕ) (hc : 0 < C)
    (he : (((tests q d h L e + c:ℕ):ℝ) * log 2)*C + u*y ≤
       (1-u)*u*p*(tail q d l b)) :
    2^tests q d h L e * failBound u y p C (tail q d l b) ≤ 1/2^c := by
  rw [le_div_iff₀ (by positivity),mul_right_comm,← pow_add,failBound,
    ← exp_log (show 0 < (2:ℝ)^_ by positivity),log_pow,← exp_add,exp_le_one_iff]
  rw [← sub_nonpos] at he
  field_simp; linarith

end Cube
