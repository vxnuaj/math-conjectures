import EvenKhintchine.RootPair
import EvenKhintchine.Maximum

noncomputable section
namespace EK.SqrtChord
open Finset MeasureTheory Real
variable {m n : ℕ} {p : ℝ}

private theorem mean (a : Fin n → ℝ) : ∑ i,a i^2*√(loc n (a i)) = ∑ i,|a i| := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a i = 0
  · simp [h]
  rw [loc,if_neg h,sqrt_inv,sqrt_sq_eq_abs,← sq_abs, sq,mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr h),
    mul_one]

private theorem total_price (a : Fin n → ℝ) (ha : ∑ i,a i^2=1) :
    ∑ i,a i^2*price m p (loc n (a i)) = eta p*(fourth a - 1/(m:ℝ)) := by
  have hh (i : Fin n) : a i^2*price m p (loc n (a i)) =
      eta p*(a i^4-a i^2*(1/(m:ℝ))) := by
    by_cases h : a i = 0
    · rw [h]; ring
    rw [price,loc,if_neg h,one_div,inv_inv,eta]
    ring
  simp_rw [hh,← mul_sum,sum_sub_distrib,← sum_mul,ha,one_mul,fourth]

theorem good (hm : 6 ≤ m) (he : Even m) (hn : 6 ≤ n)
    (a : Fin n → ℝ) (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| ≤ √(m:ℝ))
    (hg : ∀ i, 7/4 ≤ loc n (a i)) (hp : 2 < p) (hq : p < 3) :
    objective p a ≤ moment (flat m) p + eta p*(1/(m:ℝ)) := by
  let μ := nu p
  have law : ScaleLaw p μ := scale_law hp hq
  have h : Comparisons n p μ :=
    ⟨fun _ h => gap_int law (by omega) (by linarith),
     fun _ _ h k => wave_distance law (by linarith) (by linarith),
     (scalar hn hp hq).single, (scalar hn hp hq).pair⟩
  have hg' : Good a := fun i => by linarith [hg i]
  let s := fun i => loc n (a i)
  have hg1 (i) : 1 ≤ s i := by unfold s;linarith [hg i]
  have hi (i) := gap_int law (by omega : 1 ≤ m) (hg1 i)
  let f := fun i x => a i ^ 2 * (gap m (s i) x + (wave (s i) x - bar a x)^2)
  have hj : ∀ i ∈ univ, Integrable (f i) μ := fun i _ =>
    ((hi i).add (var_int h a ha hg' i)).const_mul _
  have ht := transfer (fun i => √(s i)) (fun i => a i^2) (fun i => cost m p μ (s i)) (√(m:ℝ))
    (fun i => wave (s i)) (bar a) (fun _ => sq_nonneg _) ha ((mean a).trans_le hs)
    (var_int h a ha hg') (fun i j => h.dist _ _ (hg' i) (hg' j))
    (fun i hle => (scalar hm hp hq).single _ (hg' i)
      ((sqrt_le_sqrt_iff (Nat.cast_nonneg (α:=ℝ) m)).mp hle))
    (fun i _ => root_pair hp hq hm (hg i))
  obtain ⟨hi1,hi2⟩ := kernel_identity law _ (flat_unit (by omega : 0 < m))
  obtain ⟨hj1,hj2⟩ := kernel_identity law a ha
  have ht' : (∫ x, ∑ i, f i x ∂μ) ≤ ∫ x, kernel (flat m) x - kernel a x ∂μ := by
    apply integral_mono (integrable_finsetSum _ hj) (hi1.sub hj1)
    intro x
    simp only [Pi.sub_apply,kernel]
    rw [even_cf he,show wave ↑m x ^ 2 - 1 + x ^ 2 / 2 - (cf a x - 1 + x ^ 2 / 2) =
        wave ↑m x ^ 2 - cf a x by ring]
    exact variance (fun i => a i^2) (fun i => wave (s i) x) ha _ _ (bar_bound a ha x)
  rw [integral_finsetSum _ hj,integral_sub hi1 hj1,hi2,hj2] at ht'
  have hh : ∑ i, (∫ x, f i x ∂μ) =
      (∑ i, a i ^ 2 * (cost m p μ (s i) + ∫ x, (wave (s i) x - bar a x)^2 ∂μ)) +
      eta p*(fourth a - 1/(m:ℝ)) := by
    rw [← total_price a ha, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f cost
    rw [integral_const_mul,integral_add (hi i) (var_int h a ha hg' i)]
    unfold s;ring
  rw [hh] at ht'
  unfold objective
  linarith only [ht,ht']

end EK.SqrtChord
