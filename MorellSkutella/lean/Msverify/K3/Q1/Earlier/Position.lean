/-
Q1-07/08. Common direct proof for the prefix and corrected suffix.
-/
import Msverify.K3.Q1.Earlier.Window
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {s : Finset (Fin n)}

def mode (right : Bool) (x : Letter) := B x || (right && x == a3)
def credit (p : Parameters) (right : Bool) (x : Letter) := -price p x true (mode right x)
def position (p : Parameters) (w : Fin n → Letter) (right : Bool) (s : Finset (Fin n)) :=
  window p w s true (fun i => mode right (w i))

theorem position_rhs (right : Bool) :
    (position p w right s).rhs = D p+d p-∑ i ∈ s,credit p right (w i) := by
  simp [position,window_rhs,credit,wt]

theorem best_mode (p : Parameters) (x : Letter) (h : Bool) :
    price p x true (mode true x) ≤ price p x true h := by
  have hp := p.beta_pos
  have hq := p.beta_lt_one
  cases h <;> cases x <;>
    simp [mode,price,wt,A,B,t,out,d,D,max_eq_left p.beta_nonneg,max_eq_right (neg_nonpos.mpr p.beta_nonneg)] <;>
    nlinarith

theorem a3_credit (p : Parameters) (right : Bool) :
    credit p right a3 = 3+p.alpha+(if right then p.beta*(1-p.beta) else 0) := by
  cases right <;> simp [credit,price,wt,A,B,t,mode,d,D,
    max_eq_left p.beta_nonneg,max_eq_right (neg_nonpos.mpr p.beta_nonneg)]
  ring

theorem short_credit (p : Parameters) (right : Bool) {x : Letter}
    (he : out x = false) (hn : x ≠ a3) :
    (1+p.beta/2)*(t x : ℝ) ≤ credit p right x := by
  cases x <;> simp [out] at he hn
  all_goals
    simp [credit,price,wt,A,B,t,mode,d,out,max_eq_right (neg_nonpos.mpr p.beta_nonneg)] <;>
      linarith [p.beta_pos,p.beta_le_alpha]

theorem positive_credit (p : Parameters) (right : Bool) {x : Letter} (ht : 0 < t x) :
    1+p.beta ≤ credit p right x := by
  cases x <;> simp [t] at ht
  all_goals first
    | rw [a3_credit]; split <;> nlinarith [p.beta_pos,p.beta_lt_one,p.beta_le_alpha]
    | simp [credit,price,wt,A,B,t,mode,d,max_eq_right (neg_nonpos.mpr p.beta_nonneg)] <;>
        linarith [p.beta_pos,p.beta_le_alpha]

theorem four_credit (p : Parameters) (right : Bool) (he : ∀ i ∈ s, out (w i) = false)
    (ht : 4 ≤ cnt w s t) : D p+d p < ∑ i ∈ s, credit p right (w i) := by
  by_cases ha : ∃ i ∈ s, w i = a3
  · obtain ⟨i,hi,h3⟩ := ha
    have hp : 0 < cnt w (s.erase i) t := by
      unfold cnt at ht ⊢
      rw [← sum_erase_add _ _ hi] at ht
      rw [h3,show t a3 = 3 by rfl] at ht
      norm_num at ht
      linarith
    obtain ⟨j,hj,hj',_⟩ := last_of_positive _ _ hp
    have hle : credit p right (w j) ≤ ∑ k ∈ s.erase i, credit p right (w k) := by
      apply single_le_sum _ hj
      intro k hk
      have ho := he k (mem_of_mem_erase hk)
      by_cases hk' : 0 < t (w k)
      · linarith [positive_credit p right hk',p.beta_pos]
      cases h : w k <;> simp [h,t,out,credit,price,A,B] at ho hk' ⊢
    rw [← sum_erase_add _ _ hi,h3,a3_credit]
    unfold D d
    split <;> nlinarith [positive_credit p right hj',p.beta_pos,p.beta_lt_one]
  push Not at ha
  have hl : (1+p.beta/2)*cnt w s t ≤ ∑ i ∈ s, credit p right (w i) := by
    rw [cnt,mul_sum]
    exact sum_le_sum fun i hi => short_credit p right (he i hi) (ha i hi)
  unfold D d
  nlinarith [p.alpha_lt_one,p.beta_pos]

theorem position_pass (p : Parameters) (right : Bool) (he : ∀ i ∈ s, out (w i) = false)
    (ht : 4 ≤ cnt w s t) : (position p w right s).pass := by
  refine ⟨window_cols _ _ _,?_⟩
  rw [position_rhs]
  exact sub_neg.mpr (four_credit p right he ht)

/-- Strictly before every exit or strictly after every exit.
If there are none each side is the whole word. -/
def side (w : Fin n → Letter) (right : Bool) :=
  univ.filter fun i => ∀ e, out (w e) = true → if right then e < i else i < e

theorem side_spec {right : Bool} {i : Fin n} :
    i ∈ side w right ↔ ∀ e, out (w e) = true → if right then e < i else i < e := by
  simp [side]

def clipped (w : Fin n → Letter) (right : Bool) (b : Fin n) :=
  side w right ∩ Iic b

theorem side_span {right : Bool} {b : Fin n} (hb : b ∈ side w right) :
    Span w (clipped w right b) ∧ ∀ i ∈ clipped w right b, out (w i) = false := by
  have he (i : Fin n) (hi : i ∈ side w right) : out (w i) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := side_spec.mp hi i h
    cases right <;> simp at hh
  refine ⟨?_,fun i hi => he i (mem_inter.mp hi).1⟩
  cases right
  · have hs : Iic b ⊆ side w false := by
      intro i hi
      apply side_spec.mpr
      intro e hx
      exact lt_of_le_of_lt (mem_Iic.mp hi) (side_spec.mp hb e hx)
    rw [clipped,inter_eq_right.mpr hs]
    exact leftSpan (he b hb)
  let r := univ.filter fun i => out (w i) = true
  by_cases hn : r.Nonempty
  · let e := max' r hn
    have hx : out (w e) = true := (mem_filter.mp (max'_mem r hn)).2
    have heb : e < b := side_spec.mp hb e hx
    refine ⟨b,Iic e,he b hb,.inr ⟨e,hx,rfl⟩,Iic_subset_Iic.mpr heb.le,?_⟩
    ext i
    simp only [clipped,mem_inter,mem_Iic,mem_sdiff,not_le]
    constructor
    · exact fun h => ⟨h.2,side_spec.mp h.1 e hx⟩
    intro h
    exact ⟨side_spec.mpr fun j hj =>
      lt_of_le_of_lt (le_max' r j (mem_filter.mpr ⟨mem_univ _,hj⟩)) h.2,h.1⟩
  have hs : Iic b ⊆ side w true :=
    fun _ _ => side_spec.mpr fun i hi => (hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim
  rw [clipped,inter_eq_right.mpr hs]
  exact leftSpan (he b hb)

/-- P4 (right=false) and corrected S4 (right=true). The pivot is
the last positive entry of the chosen boundary. -/
theorem boundary (p : Parameters) (right : Bool) (ht : 4 ≤ cnt w (side w right) t) :
    ∃ b ∈ side w right, 0 < t (w b) ∧
      (∀ i ∈ side w right, 0 < t (w i) → i ≤ b) ∧
      Rows p w (position p w right (clipped w right b)) ∧
      (position p w right (clipped w right b)).pass := by
  obtain ⟨b,hb,hb',hl⟩ := last_of_positive w (side w right) (by linarith)
  obtain ⟨hs,he⟩ := side_span hb
  refine ⟨b,hb,hb',hl,window_rows hs _ _,position_pass p right he ?_⟩
  have eq : cnt w (clipped w right b) t = cnt w (side w right) t := by
    apply sum_subset inter_subset_left
    intro i hi hno
    have hz : t (w i) = 0 := Nat.eq_zero_of_not_pos fun h =>
      hno (mem_inter.mpr ⟨hi,mem_Iic.mpr (hl i hi h)⟩)
    simp [hz]
  exact ht.trans eq.ge

end
end Msverify.K3.Q1.Earlier
