import Covering.Law

/-! Uniform edge choices and distribution functions for finite laws. -/
open Finset Real
noncomputable section
namespace Covers.Law

variable {X : Type} [Fintype X] (P : Law X)

def step (x a : ℝ) : ℝ := if x ≤ a then 1 else 0

def cdf (g : X → ℝ) (a : ℝ) := P.avg fun x => step (g x) a

lemma cdf_mem (g : X → ℝ) (a : ℝ) : P.cdf g a ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact P.nn fun x => by unfold step; split <;> simp
  exact P.le fun x => by unfold step; split <;> simp

lemma cdf_mono (g : X → ℝ) : Monotone (P.cdf g) := by
  intro a b hab
  apply mono
  intro x
  unfold step
  split_ifs <;> first | simp | linarith

lemma cdf_cmp (g h : X → ℝ) {a b : ℝ} (hgh : ∀ x, g x ≤ a → h x ≤ b) :
    P.cdf g a ≤ P.cdf h b := by
  apply mono
  intro x
  unfold step
  by_cases h' : g x ≤ a
  · simp [h', hgh x h']
  rw [if_neg h']
  split <;> simp

def soft (g : X → ℝ) (a : ℝ) := P.avg fun x => min 1 (exp (a - g x))

lemma soft_bounds (g : X → ℝ) (a u : ℝ) :
    P.cdf g a ≤ P.soft g a ∧ P.soft g a ≤ P.cdf g (a + u) + exp (-u) := by
  constructor
  · apply P.mono
    intro x
    unfold step
    split
    · exact le_min le_rfl (one_le_exp_iff.mpr (by linarith))
    exact le_min zero_le_one (exp_pos _).le
  rw [cdf, ← P.const (exp (-u)), ← P.add]
  apply P.mono
  intro x
  unfold step
  split
  · exact (min_le_left ..).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [zero_add]
  exact (min_le_right ..).trans (exp_le_exp.mpr (by linarith))

variable (X) [Nonempty X]
def flat : Law X where
  p _ := 1 / (Fintype.card X : ℝ)
  nonneg _ := by positivity
  total := by
    have h : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [sum_const, nsmul_eq_mul, card_univ]
    field_simp

variable {I : Type} [Fintype I] [DecidableEq I] (Ω : I → Type)
  [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

lemma flat_prod : flat (∀ i, Ω i) = joint (fun i => flat (Ω i)) := by
  have h : (flat (∀ i, Ω i)).p = (joint (fun i => flat (Ω i))).p := by
    funext w
    simp [flat, joint, Fintype.card_pi, prod_inv_distrib]
  generalize flat (∀ i, Ω i) = p at *
  generalize joint (fun i => flat (Ω i)) = q at *
  cases p; cases q; simp_all

variable (Y : ∀ i, Ω i → ℝ)
def center (i : I) (x : Ω i) := Y i x - (flat (Ω i)).avg (Y i)
def μ := ∑ i, (flat (Ω i)).avg (Y i)
def σsq := variance (fun i => flat (Ω i)) (center Ω Y)

omit [Fintype I] [DecidableEq I] in
lemma center_mean (i : I) : (flat (Ω i)).avg (center Ω Y i) = 0 := by
  unfold center; rw [sub, const, sub_self]

omit [Fintype I] [DecidableEq I] in
lemma center_bounded {M : ℝ} (h : ∀ i j, Y i j ∈ Set.Icc 0 M) (i : I) (j : Ω i) :
    |center Ω Y i j| ≤ M := by
  have hu := (flat (Ω i)).le (f := Y i) (fun a => (h i a).2)
  have hl := (flat (Ω i)).ge (f := Y i) (fun a => (h i a).1)
  unfold center
  rw [abs_le]
  constructor <;> linarith [(h i j).1, (h i j).2]

omit [DecidableEq I] in
lemma total_center (w : ∀ i, Ω i) :
    totalSum (center Ω Y) w = totalSum Y w - μ Ω Y := by
  unfold totalSum center μ
  rw [sum_sub_distrib]

lemma mean_total : (flat (∀ i, Ω i)).avg (totalSum Y) = μ Ω Y := by
  unfold totalSum
  rw [flat_prod, sum_avg (joint fun i => flat (Ω i)) (fun i w => Y i (w i))]
  exact sum_congr rfl fun i _ => marginal _ i (Y i)

lemma var_total :
    (flat (∀ i, Ω i)).avg (fun w => (totalSum Y w - μ Ω Y)^2) = σsq Ω Y := by
  rw [flat_prod]
  simp_rw [← total_center]
  exact moment _ _ (center_mean Ω Y)

omit [DecidableEq I] in
lemma var_bound {M : ℝ} (h : ∀ i j, Y i j ∈ Set.Icc 0 M) :
    σsq Ω Y ≤ Fintype.card I * M^2 := by
  calc
    _ ≤ ∑ _ : I, M^2 := by
      apply sum_le_sum
      intro i _
      apply le
      intro j
      have ht := center_bounded Ω Y h i j
      nlinarith [sq_abs (center Ω Y i j), abs_nonneg (center Ω Y i j)]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

lemma tails {M r : ℝ} (h : ∀ i j, Y i j ∈ Set.Icc 0 M) (hr : 0 < r) :
    (flat (∀ i, Ω i)).cdf (totalSum Y) (μ Ω Y - r) ≤ Fintype.card I * M^2 / r^2 ∧
    1 - Fintype.card I * M^2 / r^2 ≤ (flat (∀ i, Ω i)).cdf (totalSum Y) (μ Ω Y + r) := by
  let Q := flat (∀ i, Ω i)
  let g := fun w => (totalSum Y w - μ Ω Y)^2 / r^2
  have hh : Q.avg g ≤ Fintype.card I * M^2 / r^2 := by
    unfold Q g
    rw [div, var_total]
    exact div_le_div_of_nonneg_right (var_bound Ω Y h) (sq_nonneg _)
  constructor
  · apply le_trans _ hh
    apply mono
    intro w
    unfold step g
    split
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    positivity
  apply le_trans (sub_le_sub_left hh 1)
  rw [← Q.const 1, ← sub]
  apply mono
  intro w
  unfold step g
  split
  · exact sub_le_self _ (by positivity)
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith
end Covers.Law
