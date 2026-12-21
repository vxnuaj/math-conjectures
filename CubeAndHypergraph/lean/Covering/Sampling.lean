import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Finite product sampling. All probabilities are explicit sums over Boolean functions.
We allow parameters equal to zero or one, and prove that the chosen outcome lies
in the support. This matters when some types are selected with certainty.
-/
open Finset Real
namespace Covers.Sample
noncomputable section
open Classical

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

def mass (p : X → ℝ) (s : X → Bool) : ℝ :=
  ∏ i, if s i then p i else 1 - p i

def value (a : X → ℝ) (s : X → Bool) : ℝ :=
  ∑ i, if s i then a i else 0

def mean (a p : X → ℝ) := ∑ i, a i * p i

def risk (p : X → ℝ) (P : (X → Bool) → Prop) : ℝ :=
  ∑ s, if P s then mass p s else 0

omit [DecidableEq X] in
theorem mass_nonneg {p : X → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (s : X → Bool) :
    0 ≤ mass p s := by
  apply prod_nonneg
  intro i _
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem factor (p : X → ℝ) (h : X → Bool → ℝ) :
    ∑ s : X → Bool, mass p s * ∏ i, h i (s i) =
      ∏ i, (p i * h i true + (1 - p i) * h i false) := by
  let g := fun (i : X) (b : Bool) => (if b then p i else 1 - p i) * h i b
  simpa only [g, Fintype.sum_bool, prod_mul_distrib, mass, if_true, Bool.false_eq_true, if_false] using (Fintype.prod_sum g).symm

theorem mass_total (p : X → ℝ) : ∑ s, mass p s = 1 := by
  simpa using factor p (fun _ _ => 1)

theorem marginal (p : X → ℝ) (x : X) :
    ∑ s, (if s x then mass p s else 0) = p x := by
  let h := fun (i : X) (b : Bool) => if x = i then (if b then (1 : ℝ) else 0) else 1
  have l (s : X → Bool) : ∏ i, h i (s i) = if s x then 1 else 0 :=
    Fintype.prod_ite_eq x (fun i => if s i then 1 else 0)
  have r (i : X) : p i * h i true + (1 - p i) * h i false =
      if x = i then p i else 1 := by
    by_cases hx : x = i <;> simp [h,hx]
  have q := factor p h
  simp_rw [l, r] at q
  simpa [mul_ite, Fintype.prod_ite_eq] using q

theorem expected (p a : X → ℝ) :
    ∑ s, mass p s * value a s = mean a p := by
  unfold value mean
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← marginal p i, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  split <;> simp_all [mul_comm]

omit [DecidableEq X] in
theorem forced {p : X → ℝ} {s : X → Bool} (hs : 0 < mass p s)
    {i : X} (hi : p i = 1) : s i = true := by
  by_contra h
  have q : mass p s = 0 := prod_eq_zero (mem_univ i) (by simp [h,hi])
  exact hs.ne' q

lemma exp_small {x u : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) :
    exp (-x) ≤ 1 - (1-u)*x := by
  have h : (1+x)*exp (-x) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (show 1+x ≤ exp x by linarith [add_one_le_exp x])
      (exp_pos _).le).trans
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h' := add_one_le_exp (-x)
  nlinarith [mul_le_mul_of_nonneg_left hu hx, mul_le_mul_of_nonneg_left h' hx]

lemma single_bound {p a u : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hu : 0 ≤ u) :
    p * exp (-(u*a)) + (1-p) ≤ exp (-(1-u)*u*(a*p)) := by
  have e := exp_small (mul_nonneg hu ha) (mul_le_of_le_one_right hu ha')
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left e hp]

theorem mgf_fixed (p a : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 ≤ a i ∧ (a i ≤ 1 ∨ p i = 1)) {u : ℝ} (hu : 0 ≤ u) :
    ∑ s, mass p s * exp (-(u * value a s)) ≤ exp (-(1-u)*u*mean a p) := by
  let h (i : X) (b : Bool) := if b then exp (-(u*a i)) else 1
  have l (s : X → Bool) : exp (-(u * value a s)) = ∏ i, h i (s i) := by
    rw [← neg_mul, value, mul_sum, exp_sum]
    refine prod_congr rfl fun i _ => ?_
    cases hs : s i <;> simp [h, neg_mul]
  simp_rw [l]
  rw [factor, mean, mul_sum, exp_sum]
  apply prod_le_prod
  · intro i _
    have h1 := (hp i).1
    have h2 := sub_nonneg.mpr (hp i).2
    simp only [h, if_true, Bool.false_eq_true, if_false]
    positivity
  · intro i _
    rcases (ha i).2 with he | he
    · simpa [h] using single_bound (hp i).1 (ha i).1 he hu
    · simp only [h, he, if_true, Bool.false_eq_true, if_false, one_mul, sub_self, mul_one,
        add_zero, exp_le_exp]
      linarith [mul_nonneg (sq_nonneg u) (ha i).1]

/-- Exponential moment bound for a lower tail, allowing events described only
on positive-mass outcomes. -/
theorem lowerTail_fixed (p a : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 ≤ a i ∧ (a i ≤ 1 ∨ p i = 1)) {u r : ℝ} (hu : 0 ≤ u)
    (P : (X → Bool) → Prop) (hP : ∀ s, 0 < mass p s → P s → value a s ≤ r) :
    risk p P ≤ exp (u * r - (1-u)*u*mean a p) := by
  have h : risk p P * exp (-(u*r)) ≤ ∑ s, mass p s * exp (-(u * value a s)) := by
    rw [risk, sum_mul]
    apply sum_le_sum
    intro s _
    have hn := mass_nonneg hp s
    rcases hn.eq_or_lt with hm | hm
    · simp [← hm]
    split
    next he =>
      apply mul_le_mul_of_nonneg_left _ hn
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hP s hm he) hu))
    next => rw [zero_mul]; exact mul_nonneg hn (exp_pos _).le
  apply le_of_mul_le_mul_right _ (exp_pos (-(u*r)))
  rw [← exp_add, show u*r-(1-u)*u*mean a p + -(u*r) = -(1-u)*u*mean a p by ring]
  exact h.trans (mgf_fixed p a hp ha hu)

theorem chernoff_fixed (p a : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, 0 ≤ a i ∧ (a i ≤ 1 ∨ p i = 1)) {e r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : 0 ≤ r) (hm : (1+e)*r ≤ mean a p)
    (P : (X → Bool) → Prop) (hP : ∀ s, 0 < mass p s → P s → value a s ≤ r) :
    risk p P ≤ exp (-(e^2*r/8)) := by
  apply (lowerTail_fixed p a hp ha (u := e/4) (by positivity) P hP).trans
  apply exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (1-e/4)*(e/4) from mul_nonneg (by linarith) (by positivity))
  have h2 := mul_le_mul_of_nonneg_right he' (show 0 ≤ e^2*r by positivity)
  linarith

theorem lowerTail (p a : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {u r : ℝ} (hu : 0 ≤ u)
    (P : (X → Bool) → Prop) (hP : ∀ s, 0 < mass p s → P s → value a s ≤ r) :
    risk p P ≤ exp (u * r - (1-u)*u*mean a p) :=
  lowerTail_fixed p a hp (fun i => ⟨(ha i).1, Or.inl (ha i).2⟩) hu P hP

theorem chernoff (p a : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) {e r : ℝ} (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : 0 ≤ r) (hm : (1+e)*r ≤ mean a p)
    (P : (X → Bool) → Prop) (hP : ∀ s, 0 < mass p s → P s → value a s ≤ r) :
    risk p P ≤ exp (-(e^2*r/8)) :=
  chernoff_fixed p a hp (fun i => ⟨(ha i).1, Or.inl (ha i).2⟩) he he' hr hm P hP

theorem impossible (p : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (P : (X → Bool) → Prop) (hP : ∀ s, 0 < mass p s → ¬P s) :
    risk p P = 0 := by
  apply sum_eq_zero
  intro s _
  split
  next h => exact le_antisymm (le_of_not_gt fun e => hP s e h) (mass_nonneg hp s)
  exact rfl

theorem union (p : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (P : Y → (X → Bool) → Prop) :
    risk p (fun s => ∃ y, P y s) ≤ ∑ y, risk p (P y) := by
  unfold risk
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_le_sum
  intro s _
  have hn : ∀ y ∈ (univ : Finset Y), 0 ≤ if P y s then mass p s else 0 := by
    intro y _
    split
    · exact mass_nonneg hp s
    exact le_rfl
  split
  next h =>
    obtain ⟨y, hy⟩ := h
    simpa [hy] using single_le_sum hn (mem_univ y)
  exact sum_nonneg hn

/-- Simultaneous success with control of cost by the unconditional average. -/
theorem choose (p : X → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (P : Y → (X → Bool) → Prop) (cost : (X → Bool) → ℝ)
    (hc : ∀ s, 0 ≤ cost s) {η c : ℝ} (hη : η < 1) (hc' : 0 ≤ c)
    (hfail : ∑ y, risk p (P y) ≤ η)
    (hcost : ∑ s, mass p s * cost s ≤ (1-η)*c) :
    ∃ s, 0 < mass p s ∧ (∀ y, ¬P y s) ∧ cost s ≤ c := by
  let B := fun s => ∃ y, P y s
  let g := fun s => if B s then 0 else mass p s
  have g0 (s) : 0 ≤ g s := by
    unfold g
    split
    · exact le_rfl
    exact mass_nonneg hp s
  have eq : ∑ s, g s + risk p B = 1 := by
    rw [risk, ← sum_add_distrib, ← mass_total p]
    apply sum_congr rfl
    intro s _
    unfold g
    split <;> simp
  have b : risk p B ≤ η := (union p hp P).trans hfail
  have ge : 1-η ≤ ∑ s, g s := by linarith
  obtain ⟨s₀,hs₀⟩ : ∃ s, 0 < g s := by
    by_contra! h
    exact (lt_of_lt_of_le (sub_pos.mpr hη) ge).not_ge (sum_nonpos (fun s _ => h s))
  by_contra h
  have one (s) (hs : 0 < g s) : g s*c < mass p s*cost s := by
    simp only [g] at hs ⊢
    split at hs
    · exact False.elim (lt_irrefl _ hs)
    next hb =>
      rw [if_neg hb]
      exact mul_lt_mul_of_pos_left (lt_of_not_ge fun hc =>
        h ⟨s,hs,not_exists.mp hb,hc⟩) hs
  have lt : (∑ s, g s*c) < ∑ s, mass p s * cost s := by
    apply sum_lt_sum _ ⟨s₀,mem_univ s₀,one s₀ hs₀⟩
    intro s _
    rcases (g0 s).eq_or_lt with hs | hs
    · rw [← hs,zero_mul]
      exact mul_nonneg (mass_nonneg hp s) (hc s)
    exact (one s hs).le
  rw [← sum_mul] at lt
  exact lt.not_ge (hcost.trans (mul_le_mul_of_nonneg_right ge hc'))
