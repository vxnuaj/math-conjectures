import Covering.Interval

/-! Exponential tilts of a finite sum of minimum weights. -/
open Finset Real
noncomputable section
namespace Covers.Tilt
open Law

variable {X : Type} [Fintype X] (g : X → ℝ)

def Z (z : ℝ) : ℝ := ∑ x, exp ((z - 1) * g x)

lemma Z_cont : Continuous (Z g) := by unfold Z; fun_prop

variable [Nonempty X]

lemma Z_pos (z : ℝ) : 0 < Z g z :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

def tilted (z : ℝ) : Law X where
  p x := exp ((z - 1) * g x) / Z g z
  nonneg x := div_nonneg (exp_pos _).le (Z_pos g _).le
  total := by simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ (Z_pos g z).ne'

lemma mean_cont : Continuous (fun z => (tilted g z).avg g) := by
  unfold avg
  apply continuous_finsetSum
  intro x _
  exact ((show Continuous fun z : ℝ => exp ((z - 1) * g x) by fun_prop).div
    (Z_cont g) (fun z => (Z_pos g z).ne')).mul continuous_const

variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  (Y : ∀ i, Ω i → ℝ)

/-- Over original product edges, so repeated images receive multiplicity weight. -/
def mass (a : ℝ) :=
  ∑ w, min (exp (-a)) (exp (-totalSum Y w))

def potential (a z : ℝ) := ∑ i, log (Z (Y i) z) - z * a

variable [∀ i, Nonempty (Ω i)]
def mean (z : ℝ) := ∑ i, (tilted (Y i) z).avg (Y i)

def centered (z : ℝ) (i : I) (x : Ω i) := Y i x - (tilted (Y i) z).avg (Y i)

def laws (z : ℝ) (i : I) := tilted (Y i) z

omit [DecidableEq I] in
lemma potential_cont (a : ℝ) : Continuous (potential Y a) := by
  unfold potential
  exact (continuous_finsetSum _ fun i _ =>
    (Z_cont (Y i)).log (fun z => (Z_pos (Y i) z).ne')).sub (by fun_prop)

omit [DecidableEq I] in
lemma balance (a : ℝ) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, (z = 0 ∨ mean Y z ≤ a) ∧ (z = 1 ∨ a ≤ mean Y z) := by
  rcases le_total a (mean Y 0) with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl, Or.inr h⟩
  rcases le_total (mean Y 1) a with g | g
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Or.inr g, Or.inl rfl⟩
  have hc : Continuous (mean Y) := continuous_finsetSum _ fun i _ => mean_cont (Y i)
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show a ∈ Set.Icc (mean Y 0) (mean Y 1) from ⟨h, g⟩)
  exact ⟨z, hz, Or.inr he.le, Or.inr he.ge⟩

lemma change_measure (a z : ℝ) (w : ∀ i, Ω i) :
    exp (potential Y a z) * (joint (laws Y z)).p w =
      exp ((z-1) * totalSum Y w - z * a) := by
  unfold potential totalSum
  simp only [joint, laws, tilted, prod_div_distrib, exp_sub, mul_sum, exp_sum]
  have he : ∏ i, exp (log (Z (Y i) z)) = ∏ i, Z (Y i) z :=
    prod_congr rfl fun i _ => exp_log (Z_pos _ _)
  rw [he]
  have hn : 0 < ∏ i, Z (Y i) z := prod_pos fun i _ => Z_pos _ _
  field_simp

theorem mass_upper (a : ℝ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    mass Y a ≤ exp (potential Y a z) := by
  calc
    _ ≤ ∑ w, exp (potential Y a z) * (joint (laws Y z)).p w := by
      apply sum_le_sum
      intro w _
      rw [change_measure]
      rcases le_total a (totalSum Y w) with h | h
      · apply (min_le_right ..).trans
        rw [exp_le_exp]
        nlinarith [hz.1]
      apply (min_le_left ..).trans
      rw [exp_le_exp]
      nlinarith [hz.2]
    _ = _ := by rw [← mul_sum, total, mul_one]

omit [Fintype I] [DecidableEq I] in
lemma center_zero (z : ℝ) (i : I) : (laws Y z i).avg (centered Y z i) = 0 := by
  unfold centered laws
  rw [sub, const, sub_self]

omit [Fintype I] [DecidableEq I] in
lemma center_bound {M : ℝ} (hb : ∀ i x, Y i x ∈ Set.Icc 0 M) (z : ℝ) (i : I) (x : Ω i) :
    |centered Y z i x| ≤ M := by
  have h := (laws Y z i).le (f := Y i) (fun a => (hb i a).2)
  have h' := (laws Y z i).ge (f := Y i) (fun a => (hb i a).1)
  unfold laws at *
  unfold centered
  rw [abs_le]
  constructor <;> linarith [(hb i x).1, (hb i x).2]

omit [DecidableEq I] in
lemma center_sum (z : ℝ) (w : ∀ i, Ω i) :
    totalSum (centered Y z) w = totalSum Y w - mean Y z := by
  unfold totalSum centered mean
  rw [sum_sub_distrib]

private lemma exponent_aux {s a r m z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (h₁ : z = 0 ∨ m ≤ a) (h₂ : z = 1 ∨ a ≤ m) (hr : |s - m| ≤ r) :
    exp (-r) * exp ((z-1)*s - z*a) ≤ min (exp (-a)) (exp (-s)) := by
  have hr' := abs_le.mp hr
  have h : 0 ≤ r := (abs_nonneg _).trans hr
  rw [← exp_add, le_min_iff, exp_le_exp, exp_le_exp]
  constructor
  · rcases h₂ with rfl | h₂
    · linarith
    nlinarith [hz.2, hz.1, mul_nonneg hz.1 h]
  · rcases h₁ with rfl | h₁
    · linarith
    nlinarith [hz.1, hz.2, mul_nonneg (sub_nonneg.mpr hz.2) h]

def loss (M : ℝ) (d : ℕ) := exp (-(2*M)) * (1 / (8 * √(d + 1 : ℝ)))

lemma loss_pos (M : ℝ) (d : ℕ) : 0 < loss M d := by unfold loss; positivity

theorem mass_lower (a : ℝ) {M : ℝ} (hm : 0 < M) (hb : ∀ i x, Y i x ∈ Set.Icc 0 M) :
    ∃ z ∈ Set.Icc (0:ℝ) 1,
      loss M (Fintype.card I) * exp (potential Y a z) ≤ mass Y a := by
  obtain ⟨z, hz, h₁, h₂⟩ := balance Y a
  refine ⟨z, hz, ?_⟩
  let P := joint (laws Y z)
  let f := fun w => inside (2*M) (totalSum (centered Y z) w)
  have h : 1 / (8 * √(Fintype.card I + 1 : ℝ)) ≤ P.avg f :=
    small_ball _ _ (center_zero Y z) (center_bound Y hb z) hm
  calc
    _ ≤ exp (-(2*M)) * P.avg f * exp (potential Y a z) := by unfold loss; gcongr
    _ = ∑ w, exp (-(2*M)) * exp ((z-1) * totalSum Y w - z*a) * f w := by
      rw [avg, mul_sum, sum_mul]
      apply sum_congr rfl
      intro w _
      rw [← change_measure]
      dsimp [P]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro w _
      unfold f inside
      rw [center_sum]
      split
      · rw [mul_one]
        exact exponent_aux hz h₁ h₂ (by assumption)
      rw [mul_zero]
      exact le_min (exp_pos _).le (exp_pos _).le
end Covers.Tilt
