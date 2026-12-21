import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace EK
open MeasureTheory Finset
variable {ι : Type*} [Fintype ι]

/-- A supporting line for finitely many costs. The slope can be chosen
nonpositive because the constraint on the barycentre is one-sided. -/
theorem support (s d : ι → ℝ) (N : ℝ)
    (single : ∀ i, s i ≤ N → 0 ≤ d i)
    (pair : ∀ i j, s i < N → N < s j →
      0 ≤ (s j - N)*d i + (N - s i)*d j) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i, b * (N - s i) ≤ d i := by
  classical
  by_cases h : ∃ j, d j < 0
  · let S := univ.filter fun j => d j < 0
    have hs : S.Nonempty := by simpa [S, Finset.Nonempty] using h
    obtain ⟨j,hj,hmax⟩ := exists_max_image S (fun j => -d j / (s j - N)) hs
    have hj' := (mem_filter.mp hj).2
    have hjn : N < s j := lt_of_not_ge fun hle => (single j hle).not_gt hj'
    have hb := div_nonneg (neg_nonneg.mpr hj'.le) (sub_nonneg.mpr hjn.le)
    refine ⟨_, hb, fun i => ?_⟩
    rcases lt_or_ge (s i) N with hi|hi
    · rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hjn)]
      linarith [pair i j hi hjn]
    · by_cases hdi : d i < 0
      · have hin : N < s i := lt_of_not_ge fun hle => (single i hle).not_gt hdi
        have hh := (div_le_iff₀ (sub_pos.mpr hin)).mp
          (hmax i (mem_filter.mpr ⟨mem_univ _, hdi⟩))
        linarith
      · exact (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr hi)).trans (not_lt.mp hdi)
  · push Not at h
    exact ⟨0, le_rfl, fun i => by simpa using h i⟩

theorem mix (s w d : ι → ℝ) (N : ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (mean : ∑ i, w i*s i ≤ N)
    (single : ∀ i, s i ≤ N → 0 ≤ d i)
    (pair : ∀ i j, s i < N → N < s j →
      0 ≤ (s j - N)*d i + (N - s i)*d j) :
    0 ≤ ∑ i, w i*d i := by
  obtain ⟨b,hb,h⟩ := support s d N single pair
  calc
    0 ≤ b * (N - ∑ i, w i*s i) := mul_nonneg hb (sub_nonneg.mpr mean)
    _ = ∑ i, w i*(b*(N-s i)) := by
      conv_lhs => rw [← one_mul N, ← mass, sum_mul, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intros
      ring
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem cosine_bound (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) (x : ℝ) :
    ∏ i, Real.cos (a i*x) ≤
      (∑ i, a i ^ 2 * |Real.cos (a i*x)| ^ ((a i ^ 2 : ℝ)⁻¹/2)) ^ 2 := by
  let z := fun i => |Real.cos (a i*x)| ^ ((a i ^ 2 : ℝ)⁻¹/2)
  have hz (i) : 0 ≤ z i := Real.rpow_nonneg (abs_nonneg _) _
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun i => a i^2) z
    (fun i _ => sq_nonneg _) ha (fun i _ => hz i)
  apply le_trans (le_abs_self _)
  rw [abs_prod]
  apply le_trans _ (pow_le_pow_left₀
    (prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h 2)
  rw [← prod_pow]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  by_cases hi : a i = 0
  · simp [hi]
  unfold z
  rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul_natCast (abs_nonneg _),
    show ((a i^2 : ℝ)⁻¹ / 2 * a i^2 * (↑(2:ℕ) : ℝ)) = 1 by norm_num; field_simp,
    Real.rpow_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrated two-point comparisons suffice for the full finite law.
D includes any affine-in-the-law correction, e.g. the stability penalty. -/
theorem transfer (s w D : ι → ℝ) (N : ℝ) (h : ι → Ω → ℝ) (H : Ω → ℝ)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (mean : ∑ i, w i*s i ≤ N)
    (hv : ∀ i, Integrable (fun x => (h i x-H x)^2) μ)
    (hr : ∀ i j, Integrable (fun x => (h i x-h j x)^2) μ)
    (single : ∀ i, s i ≤ N → 0 ≤ D i)
    (pair : ∀ i j, s i < N → N < s j →
      0 ≤ (s j-N)*D i + (N-s i)*D j +
        (s j-N)*(N-s i)/(s j-s i) * ∫ x, (h i x-h j x)^2 ∂μ) :
    0 ≤ ∑ i, w i*(D i + ∫ x, (h i x-H x)^2 ∂μ) := by
  apply mix s w _ N hw mass mean
  · exact fun i hi => add_nonneg (single i hi) (integral_nonneg (fun _ => sq_nonneg _))
  intro i j hi hj
  let a := s j-N
  let b := N-s i
  have hp : 0 < s j-s i := by linarith
  have hineq : a*b/(s j-s i) * (∫ x, (h i x-h j x)^2 ∂μ) ≤
      a * (∫ x, (h i x-H x)^2 ∂μ) + b * (∫ x, (h j x-H x)^2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hv i).const_mul a) ((hv j).const_mul b)]
    apply integral_mono ((hr i j).const_mul _) (((hv i).const_mul a).add ((hv j).const_mul b))
    intro x
    dsimp
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, show s j-s i = a+b by unfold a b; ring]
    nlinarith only [sq_nonneg (a*(h i x-H x)+b*(h j x-H x))]
  unfold a b at hineq
  linarith only [pair i j hi hj, hineq]

theorem variance (w h : ι → ℝ) (mass : ∑ i, w i = 1)
    (G P : ℝ) (hP : P ≤ (∑ i, w i*h i)^2) :
    ∑ i, w i * (G - h i ^ 2 + (h i - ∑ j, w j*h j)^2) ≤ G - P := by
  let H := ∑ j, w j*h j
  calc
    _ = ∑ i, (w i*(G+H^2) - w i*h i*(2*H)) := by
      apply sum_congr rfl
      intros
      unfold H
      ring
    _ ≤ _ := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, mass]
      change P ≤ H^2 at hP
      change 1 * (G + H ^ 2) - H * (2 * H) ≤ G - P
      linarith
end EK
