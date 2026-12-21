import Covering.Capped

/-! Simultaneous bounded-cost rounding of rows with multiplicities. -/
open Finset Real
namespace Covers.Sample
noncomputable section
open Classical

variable {E X Y : Type} [Fintype E] [Fintype X] [DecidableEq X] [Fintype Y]

def hits (f : E → X) (s : X → Bool) := (univ.filter fun i => s (f i)).card

/-- Deterministic marks may be counted without truncation. -/
def adjusted (z : ℝ) (p : X → ℝ) (f : E → X) (x : X) :=
  if p x = 1 then z * (Cap.fiber f x).card else Cap.term z f x

omit [Fintype X] in
lemma adjusted_mem {z : ℝ} (hz : 0 ≤ z) (p : X → ℝ) (f : E → X) (x : X) :
    0 ≤ adjusted z p f x ∧ (adjusted z p f x ≤ 1 ∨ p x = 1) := by
  unfold adjusted
  split
  · exact ⟨by positivity, Or.inr (by assumption)⟩
  exact ⟨(Cap.term_mem hz f x).1, Or.inl (Cap.term_mem hz f x).2⟩

omit [Fintype X] in
lemma adjusted_ge (z : ℝ) (p : X → ℝ) (f : E → X) (x : X) :
    Cap.term z f x ≤ adjusted z p f x := by
  unfold adjusted
  split
  · exact min_le_left .. 
  exact le_rfl

lemma paid (p : X → ℝ) (f : E → X) (s : X → Bool) {z : ℝ} :
    value (adjusted z p f) s ≤ z * hits f s := by
  have h : (hits f s : ℝ) = ∑ i : E, if s (f i) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [h,← sum_fiberwise univ f, mul_sum]
  apply sum_le_sum
  intro i _
  have e : (∑ j ∈ univ.filter (fun j => f j = i), if s (f j) then (1:ℝ) else 0) =
      (Cap.fiber f i).card * (if s i then (1:ℝ) else 0) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rw [e]
  cases h : s i <;> simp [adjusted,Cap.term]
  split <;> simp

theorem fail (p : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (f : E → X) {t : ℕ} {e z : ℝ} (hz : 0 ≤ z) (he : 0 ≤ e) (he' : e ≤ 1)
    (budget : t ≤ (univ.filter fun i => p (f i) = 1).card ∨
      (1+e)*(z*t) ≤ ∑ x ∈ univ.image f, adjusted z p f x * p x) :
    risk p (fun s => hits f s < t) ≤ exp (-(e^2*(z*t)/8)) := by
  rcases budget with h|h
  · apply le_trans _ (exp_pos _).le
    apply le_of_eq
    refine impossible p hp _ fun s hs => not_lt_of_ge (h.trans (card_le_card ?_))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,forced hs (mem_filter.mp hi).2⟩
  · refine chernoff_fixed p (adjusted z p f) hp (adjusted_mem hz p f) he he' (by positivity)
      (h.trans ?_) _ ?_
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg (adjusted_mem hz p f i).1 (hp i).1)
    · intro s _ hs
      exact (paid p f s).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.le) hz)

/-- Simultaneously hit each row at least t times. Each row may identify
different original indices, and some rows may be paid deterministically. -/
theorem cover (p : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (F : Y → E → X) {t : ℕ} {e z : ℝ} (hz : 0 ≤ z) (he : 0 ≤ e) (he' : e ≤ 1)
    (budget : ∀ y, t ≤ (univ.filter fun i => p (F y i) = 1).card ∨
      (1+e)*(z*t) ≤ ∑ x ∈ univ.image (F y), adjusted z p (F y) x * p x)
    (cost : (X → Bool) → ℝ) (hc : ∀ s, 0 ≤ cost s)
    {η c : ℝ} (hη : η < 1) (hc' : 0 ≤ c)
    (hfail : Fintype.card Y * exp (-(e^2*(z*t)/8)) ≤ η)
    (hcost : ∑ s, mass p s * cost s ≤ (1-η)*c) :
    ∃ s, (∀ y, t ≤ hits (F y) s) ∧ cost s ≤ c := by
  let P := fun y s => hits (F y) s < t
  have bd : ∑ y, risk p (P y) ≤ η := by
    apply (sum_le_sum (s := univ) fun y _ => fail p hp (F y) hz he he' (budget y)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hfail
  obtain ⟨s,_,hs,hs'⟩ := choose p hp P cost hc hη hc' bd hcost
  exact ⟨s,fun y => le_of_not_gt (hs y),hs'⟩

theorem filter_mean {V : Type} (p : X → ℝ) (T : Finset V) (v : V → X) :
    ∑ s : X → Bool, mass p s * ((T.filter fun i => s (v i)).card : ℝ) =
      ∑ i ∈ T, p (v i) := by
  have eq (s : X → Bool) :
      ((T.filter fun i => s (v i)).card : ℝ) = ∑ i ∈ T, if s (v i) then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [eq, mul_sum, mul_ite, mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => marginal p (v i)
