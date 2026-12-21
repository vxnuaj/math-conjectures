import EvenKhintchine.Fourier

noncomputable section
namespace EK
open Finset MeasureTheory
variable {n : ℕ} {μ : Measure ℝ} {p : ℝ}

/-- At zero the location is immaterial because the corresponding weight is zero. -/
def loc (n : ℕ) (b : ℝ) := if b = 0 then (n:ℝ) else (b^2)⁻¹

def Good (a : Fin n → ℝ) : Prop := ∀ i, 17/10 ≤ loc n (a i)

def bar (a : Fin n → ℝ) (x : ℝ) := ∑ i, a i ^ 2 * wave (loc n (a i)) x

theorem bar_bound (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) (x : ℝ) :
    cf a x ≤ bar a x ^ 2 := by
  apply (cosine_bound a ha x).trans
  apply le_of_eq
  congr 1
  unfold bar
  apply sum_congr rfl
  intro i _
  by_cases h : a i = 0
  · simp [h]
  simp only [wave, loc, if_neg h, Real.sqrt_inv, Real.sqrt_sq_eq_abs, div_inv_eq_mul]
  rcases le_total 0 (a i) with h'|h'
  · rw [abs_of_nonneg h', mul_comm x]
  · rw [abs_of_nonpos h', mul_neg, Real.cos_neg, mul_comm x]

theorem loc_mean (a : Fin n → ℝ) : ∑ i, a i^2 * loc n (a i) ≤ (n:ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      by_cases h : a i = 0
      · simp [h]
      simp [loc,h]
    _ = _ := by simp

def price (n : ℕ) (p : ℝ) (s : ℝ) := (p-2)/10000 * (1/s-1/(n:ℝ))

theorem price_sum (hn : 0 < n) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    ∑ i, a i^2 * price n p (loc n (a i)) = (p-2)*(defect a/10000) := by
  have hm : ∑ i : Fin n, (1/(n:ℝ)) = 1 := by simp [ne_of_gt hn]
  have he : defect a = ∑ i, a i^2 * (1 / loc n (a i) - 1 / (n:ℝ)) := by
    have hh (i : Fin n) : a i^2 * (1 / loc n (a i) - 1 / (n:ℝ)) =
        (a i^2 - 1 / (n:ℝ))^2 + (a i^2 - 1 / (n:ℝ)) * (1/(n:ℝ)) := by
      by_cases h : a i = 0
      · rw [h]; ring
      simp only [loc, if_neg h, one_div, inv_inv]
      ring
    simp_rw [hh]
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ha, hm, sub_self, zero_mul, add_zero]
    rfl
  rw [he, sum_div, mul_sum]
  apply sum_congr rfl
  intros
  unfold price
  ring

def gap (n : ℕ) (s x : ℝ) := wave n x ^ 2 - wave s x ^ 2
def cost (n : ℕ) (p : ℝ) (μ : Measure ℝ) (s : ℝ) :=
  (∫ x, gap n s x ∂μ) - price n p s

/-- Scalar analytic inputs. The measure is normalized by the Fourier constant. -/
structure Comparisons (n : ℕ) (p : ℝ) (μ : Measure ℝ) : Prop where
  int : ∀ s, 17/10 ≤ s → Integrable (gap n s) μ
  dist : ∀ s t, 17/10 ≤ s → 17/10 ≤ t →
    Integrable (fun x => (wave s x - wave t x)^2) μ
  single : ∀ s, 17/10 ≤ s → s ≤ (n:ℝ) → 0 ≤ cost n p μ s
  pair : ∀ s t, 17/10 ≤ s → s < (n:ℝ) → (n:ℝ) < t →
    0 ≤ (t-n)*cost n p μ s + (n-s)*cost n p μ t +
      (t-n)*(n-s)/(t-s) * ∫ x, (wave s x - wave t x)^2 ∂μ

theorem var_int (h : Comparisons n p μ) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1)
    (hg : Good a) (i : Fin n) :
    Integrable (fun x => (wave (loc n (a i)) x - bar a x)^2) μ := by
  let z := fun j x => wave (loc n (a i)) x - wave (loc n (a j)) x
  have he : (fun x => (wave (loc n (a i)) x - bar a x)^2) =
      fun x => ∑ j, ∑ k, a j^2 * a k^2 * (z j x ^2 + z k x ^2 -
       (wave (loc n (a j)) x - wave (loc n (a k)) x)^2) / 2 := by
    ext x
    have hm : wave (loc n (a i)) x - bar a x = ∑ j, a j^2 * z j x := by
      unfold bar z
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ha, one_mul]
    rw [hm, sq, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    unfold z
    ring
  rw [he]
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro k _
  exact ((((h.dist _ _ (hg i) (hg j)).add
    (h.dist _ _ (hg i) (hg k))).sub (h.dist _ _ (hg j) (hg k))).const_mul _).div_const _

theorem good_bound (hn : 0 < n) (he : Even n) (law : ScaleLaw p μ)
    (h : Comparisons n p μ) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) (hg : Good a) :
    moment a p + (p-2)*(defect a/10000) ≤ moment (flat n) p := by
  let s := fun i => loc n (a i)
  let f := fun i x => a i ^ 2 * (gap n (s i) x + (wave (s i) x - bar a x)^2)
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ =>
    ((h.int _ (hg i)).add (var_int h a ha hg i)).const_mul _
  have ht := transfer s (fun i => a i^2) (fun i => cost n p μ (s i)) n
    (fun i => wave (s i)) (bar a) (fun _ => sq_nonneg _) ha (loc_mean a)
    (var_int h a ha hg) (fun i j => h.dist _ _ (hg i) (hg j))
    (fun i => h.single _ (hg i)) (fun i j => h.pair _ _ (hg i))
  obtain ⟨h1,h2⟩ := fourier law he hn a ha
  have h3 : (∫ x, ∑ i, f i x ∂μ) ≤ ∫ x, wave n x ^ 2 - cf a x ∂μ := by
    apply integral_mono (integrable_finsetSum _ hi) h1
    intro x
    exact variance (fun i => a i^2) (fun i => wave (s i) x) ha _ _ (bar_bound a ha x)
  rw [integral_finsetSum _ hi, h2] at h3
  have hh : ∑ i, (∫ x, f i x ∂μ) =
      (∑ i, a i ^ 2 * (cost n p μ (s i) + ∫ x, (wave (s i) x - bar a x)^2 ∂μ)) +
      (p-2)*(defect a/10000) := by
    rw [← price_sum hn a ha, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f cost s
    rw [integral_const_mul, integral_add (h.int _ (hg i)) (var_int h a ha hg i)]
    ring
  rw [hh] at h3
  linarith only [ht,h3]
end EK
