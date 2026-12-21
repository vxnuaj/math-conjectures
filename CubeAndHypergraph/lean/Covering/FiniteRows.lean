import Covering.Cube
import Covering.Sampling

/-! Simultaneous multiple coverage for a finite family of tests. -/
open Finset Real
namespace Covers.Sample
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]
def indicator (A : Finset X) (x : X) : ℝ := if x ∈ A then 1 else 0
def pick (A : Finset X) (s : X → Bool) := A.filter (fun x => s x)

lemma picked (A : Finset X) (s : X → Bool) :
    value (indicator A) s = ((pick A s).card : ℝ) := by
  rw [value,← sum_subset (subset_univ A) (f := fun i => if s i then indicator A i else 0)
    (by intro x _ hx; simp [indicator,hx]),pick,card_filter,Nat.cast_sum]
  exact sum_congr rfl fun x hx => by simp [indicator,hx]

lemma constant_mean (A : Finset X) (p : ℝ) :
    mean (indicator A) (fun _ => p) = A.card*p := by
  simp [mean,indicator,ite_mul,sum_ite_mem]

theorem simple {m t : ℕ} {e : ℝ} (U : Finset X) (R : Finset (Finset X))
    (hr : ∀ A ∈ R, A ⊆ U ∧ m ≤ A.card) (hm : 0 < m) (ht : t ≤ m)
    (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hprob : R.card * exp (-(e^2*t/8)) ≤ e) :
    ∃ S ⊆ U, (∀ A ∈ R, t ≤ (S ∩ A).card) ∧
      (S.card : ℝ) * m ≤ (1+4*e)*t*U.card := by
  let p : ℝ := (1+e)*t/m
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hp : p ≤ 1
  · let riskAt := fun A : ↥R => fun s : X → Bool => (pick A.val s).card < t
    have hp0 : 0 ≤ p := by unfold p; positivity
    have hp' : ∀ _ : X, p ∈ Set.Icc (0:ℝ) 1 := fun _ => ⟨hp0,hp⟩
    have fail : ∑ A, risk (fun _ => p) (riskAt A) ≤ e := by
      have hd (A : ↥R) : risk (fun _ => p) (riskAt A) ≤ exp (-(e^2*t/8)) := by
        refine chernoff _ (indicator A.val) hp' ?_ he (by linarith)
          (Nat.cast_nonneg _) ?_ _ ?_
        · intro x; unfold indicator; split <;> simp
        · rw [constant_mean]
          apply le_trans _ (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (hr A.val A.property).2) hp0)
          exact le_of_eq (by unfold p; field_simp)
        · intro s _ h
          rw [picked]
          exact Nat.cast_le.mpr (Nat.le_of_lt h)
      refine (sum_le_sum fun A _ => hd A).trans ?_
      simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using hprob
    have hn (s : X → Bool) : 0 ≤ value (indicator U) s := by rw [picked]; positivity
    have hc : ∑ s, mass (fun _ => p) s * value (indicator U) s ≤
        (1-e)*((1+4*e)*t*U.card/m) := by
      rw [expected,constant_mean]
      have hx : 1+e ≤ (1-e)*(1+4*e) := by nlinarith
      unfold p
      apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg t)) hm'.le) (Nat.cast_nonneg U.card))
      exact le_of_eq (by ring)
    obtain ⟨s,_,good,hs⟩ := choose _ hp' riskAt _ hn (by linarith) (by positivity) fail hc
    rw [picked,le_div_iff₀ hm'] at hs
    refine ⟨pick U s,filter_subset ..,?_,hs⟩
    intro A ha
    have h : t ≤ (pick A s).card := le_of_not_gt (good ⟨A,ha⟩)
    refine h.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨(hr _ ha).1 hx,he⟩,hx⟩
  refine ⟨U,Subset.rfl,fun A h => ?_,?_⟩
  · rw [inter_eq_right.mpr (hr _ h).1]
    exact ht.trans (hr _ h).2
  have ha := (lt_div_iff₀ hm').mp (lt_of_not_ge hp)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [Nat.cast_nonneg (α := ℝ) t]

end
end Covers.Sample
