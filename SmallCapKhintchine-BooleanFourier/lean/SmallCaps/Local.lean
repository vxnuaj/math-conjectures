import SmallCaps.Basic

noncomputable section
open Finset Real
namespace SmallCaps
variable {n : ℕ}

/-- A pointwise fourth-power bound retaining half the disagreement cost. -/
theorem quartic_loss {p z w : ℝ} (hp : 0 < p) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hw' : w ≤ 2) : w * (z - p/2) ≤ (27/16) * z^4 / p^3 := by
  rcases le_total z (p/2) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr h)).trans (by positivity)
  apply (mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr h)).trans
  apply (le_div_iff₀ (by positivity : 0 < p^3)).mpr
  linarith only [mul_nonneg (sq_nonneg (3*z-2*p))
    (show 0 ≤ 3*z^2+4*z*p+4*p^2 by positivity)]

def cost (h t y : ℝ) := (27/16) * |y - h*t|^4 / (h * |t|)^3

theorem point_loss {h t y f : ℝ} (hh : 0 < h) (ht : 1 ≤ |t|) (hf : |f| ≤ 1) :
    f*y + h/2 * |f - sg t| ≤ sg t * y + cost h t y := by
  have hp : 0 < h * |t| := mul_pos hh (by linarith)
  have hw : |f - sg t| ≤ 2 := by
    have hs : |sg t| = 1 := by unfold sg; split <;> simp
    linarith [abs_sub f (sg t)]
  have e : (f - sg t) * (h*t) = - |f - sg t| * (h*|t|) := by
    unfold sg
    split
    · rename_i ht'
      rw [abs_of_nonneg ht', abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hf).2)]
      ring
    · rename_i ht'
      rw [abs_of_neg (lt_of_not_ge ht'), abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hf).1)]
      ring
  have l := quartic_loss hp (abs_nonneg (y-h*t)) (abs_nonneg (f - sg t)) hw
  have k := le_abs_self ((f - sg t) * (y-h*t))
  rw [abs_mul] at k
  have d := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hh.le ht) (abs_nonneg (f - sg t))
  unfold cost
  linarith only [e, l, k, d]

/-- No independence, symmetry or probability hypotheses beyond the finite average. -/
theorem local_stability {h : ℝ} {T S f : Cube n → ℝ}
    (hh : 0 < h) (ht : ∀ x, 1 ≤ |T x|) (hf : bounded f) :
    E (fun x => f x * S x) + h/2 * E (fun x => |f x - sg (T x)|) ≤
      E (fun x => sg (T x) * S x) + E (fun x => cost h (T x) (S x)) := by
  rw [← E_mul, ← E_add, ← E_add]
  exact E_le fun x => point_loss hh (ht x) (hf x)

theorem sg_mul (y : ℝ) : sg y * y = |y| := by
  unfold sg
  split
  · rename_i hy; simp [abs_of_nonneg hy]
  · rename_i hy; simp [abs_of_neg (lt_of_not_ge hy)]

theorem sg_bound (y : ℝ) : |sg y| ≤ 1 := by unfold sg; split <;> simp

def mass (s : Finset (Fin n)) (a : Vec n) := ∑ i ∈ s, |a i|
def block (s : Finset (Fin n)) (a : Vec n) (x : Cube n) :=
  ∑ i ∈ s, sg (a i) * X x i

/-- A Cauchy equality proof accounting also for coordinates outside the block. -/
theorem flat_of_mass {k : ℕ} {s : Finset (Fin n)} {a : Vec n}
    (ha : normSq a = 1) (hs : s.card = k) (hk : 0 < (k:ℝ))
    (he : mass s a = √(k:ℝ)) : ∀ i, |a i| = if i ∈ s then 1 / √(k:ℝ) else 0 := by
  let v := fun i => if i ∈ s then (1:ℝ) / √(k:ℝ) else 0
  have hn : ∑ i, v i ^ 2 = 1 := by
    simp only [v, ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, hs, div_pow, Real.sq_sqrt hk.le, one_pow]
    field_simp
  have hi : ∑ i, |a i| * v i = 1 := by
    simp only [v, mul_ite, mul_zero, sum_ite_mem, univ_inter, ← sum_mul]
    change mass s a * _ = _
    rw [he]
    have hp := Real.sqrt_pos_of_pos hk
    field_simp
  have hd : ∑ i, (|a i| - v i)^2 = 0 := by
    simp only [sub_sq, sq_abs, sum_add_distrib, sum_sub_distrib, mul_assoc,
      ← mul_sum, hi, hn]
    unfold normSq at ha
    linarith
  intro i
  have hi' := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (|a j| - v j))).mp hd i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi')

theorem lin_flat {k : ℕ} {s : Finset (Fin n)} {a : Vec n}
    (hk : 0 < (k:ℝ)) (he : ∀ i, |a i| = if i ∈ s then 1 / √(k:ℝ) else 0)
    (x : Cube n) : sg (lin a x) = sg (block s a x) := by
  have e : lin a x = (1 / √(k:ℝ)) * block s a x := by
    unfold lin block
    rw [← univ_inter s, ← sum_ite_mem, mul_sum]
    apply sum_congr rfl
    intro i _
    specialize he i
    split at he
    · rename_i hi
      rw [if_pos hi, ← he]
      unfold sg
      split
      · rename_i hp; simp [abs_of_nonneg hp]
      · rename_i hp; simp [abs_of_neg (lt_of_not_ge hp)]
    · rename_i hi
      rw [if_neg hi, abs_eq_zero.mp he, zero_mul, mul_zero]
  rw [e]
  unfold sg
  simp only [mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 / √(k:ℝ))]

end SmallCaps
