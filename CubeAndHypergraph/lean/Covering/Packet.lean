import Covering.Cost
import Covering.Alteration

/-! Sampling with local lists of tests. A point is added when its own
packet has a deficient test, whether or not it was eligible for the
initial sample. -/
open Finset Real Classical Covers.Sample
noncomputable section
namespace Cube.Idle
variable {X Y : Type} [Fintype Y] [DecidableEq Y]
    {p u : ℝ} {t w e : ℕ}

def allowance (w e t : ℕ) (u : ℝ) := (1+u)*((t:ℝ)+((w:ℝ)+e)/u)

lemma exp_pay (w e : ℕ) : (2:ℝ)^w*exp (-((w:ℝ)+e)) ≤ 1/(2:ℝ)^e := by
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  have h : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  simpa only [← exp_nat_mul,Nat.cast_add,mul_one] using
    pow_le_pow_left₀ (by norm_num) h (w+e)

def faulty (t : ℕ) (H : Finset (Finset Y)) (a : Y → Bool) :=
  ∃ R : ↥H, Covers.Alter.failed t R.val a

lemma risk_packet (hp : p ∈ Set.Icc (0:ℝ) 1) (hu : 0 < u)
    {H : Finset (Finset Y)} (hw : H.card ≤ 2^w)
    (hh : ∀ R ∈ H, allowance w e t u ≤ p*R.card) :
    risk (fun _ => p) (faulty t H) ≤ 1/(2:ℝ)^e := by
  apply (Covers.Sample.union _ (fun _ => hp)
    (fun R : ↥H => Covers.Alter.failed t R.val)).trans
  apply le_trans (sum_le_sum fun R _ =>
    Covers.Alter.failure R.val hp hu (hh R.val R.property))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have he : (H.card:ℝ) ≤ 2^w := by exact_mod_cast hw
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (exp_pay _ _)

def keep (t : ℕ) (f : X → Y) (E : X → Prop) (H : X → Finset (Finset Y))
    (a : Y → Bool) (x : X) := (E x ∧ a (f x) = true) ∨ faulty t (H x) a

theorem sprinkle (S : Finset X) (f : X → Y) (E : X → Prop) (H : X → Finset (Finset Y))
    (hp : 0 ≤ p) (hu : 0 < u)
    (hw : ∀ x ∈ S, (H x).card ≤ 2^w)
    (ht : ∀ x ∈ S, ∀ R ∈ H x, t ≤ R.card ∧ allowance w e t u ≤ p*R.card) :
    ∃ T ⊆ S, (T.card:ℝ) ≤ p*(S.filter E).card + (1/(2:ℝ)^e)*S.card ∧
      ∃ a : Y → Bool, (∀ x ∈ S, E x → a (f x) = true → x ∈ T) ∧
        ∀ x ∈ S, x ∉ T → ∀ R ∈ H x, t ≤ (R.filter (fun y => a y)).card := by
  by_cases high : 1 ≤ p
  · refine ⟨S.filter E,filter_subset _ _,?_,fun _ => true,fun x h he _ =>
      mem_filter.mpr ⟨h,he⟩,fun x hx _ R hr => ?_⟩
    · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) high).trans
        (le_add_of_nonneg_right (by positivity))
    simpa using (ht x hx R hr).1
  have p1 : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp,le_of_not_ge high⟩
  let take := keep t f E H
  obtain ⟨a,ha⟩ := average_risk (fun _ => p) (fun _ => p1) S take
  refine ⟨S.filter (take a),filter_subset _ _,ha.trans ?_,a,?_,?_⟩
  · have he (x) (hx : x ∈ S) :
        risk (fun _ => p) (fun a => take a x) ≤ (if E x then p else 0)+1/(2:ℝ)^e := by
      apply (risk_subadd (E := fun s => E x ∧ s (f x) = true)
        (F := faulty t (H x)) (fun _ => p1)).trans
      apply add_le_add _ (risk_packet p1 hu (hw x hx) (fun R h => (ht x hx R h).2))
      by_cases h : E x
      · simpa only [h,true_and,if_true] using (risk_bit (p:=p) (f x)).le
      simp [h,risk]
    apply (sum_le_sum he).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)
  · exact fun x hx he h => mem_filter.mpr ⟨hx,Or.inl ⟨he,h⟩⟩
  intro x hx hl R hr
  exact le_of_not_gt fun hn => hl (mem_filter.mpr ⟨hx,Or.inr ⟨⟨R,hr⟩,hn⟩⟩)

end Cube.Idle
