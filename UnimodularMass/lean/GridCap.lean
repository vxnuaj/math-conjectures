import Flatten
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix
namespace Mass.Flat
variable {n r N : ℕ}

def block (p : Law) (t : R N) := if t = 0 then peak p * ((N+1:ℕ):ℝ) else 0
def cover (J : Finset (Fin n)) (p : Fin n → Law) (l u : Vec n) (i : Fin n) (t : R N) :=
  if i ∈ J then block (p i) t else ‖phi (p i) (l i) (u i) t‖

theorem coverNN (J : Finset (Fin n)) (p : Fin n → Law) (l u : Vec n) (i : Fin n) (t : R N) :
    0 ≤ cover J p l u i t := by
  have nn := (p i).nonneg 0 |>.trans (peakMajor _ _)
  unfold cover block; split_ifs <;> positivity

theorem cap (A : Mat r n) {p : Fin n → Law} {l u : Vec n} (h : SupportBox p l u)
    (y : Vec r) (J : Finset (Fin n)) : ∀ᶠ N in atTop,
    ((N+1:ℕ):ℝ)^r * mass A p y ≤ ∑ t : Grid N r, ∏ i, cover J p l u i (freq A t i) := by
  filter_upwards [eventually_all.mpr (fun i : Fin n => eventually_ge_atTop (u i-l i).natAbs)]
    with N hN
  let w (i : Fin n) (k : ℤ) := if i ∈ J then peak (p i) else (p i).p k
  let e (i : Fin n) := if i ∈ J then l i + (N:ℤ) else u i
  have b (i : Fin n) (k : ℤ) : (p i).p k ≤ w i k := by
    unfold w; split
    · exact peakMajor _ _
    · rfl
  have pos (i) (k) := ((p i).nonneg k).trans (b i k)
  refine le_trans ?_ ((capGrid A l e w pos y N).trans ?_)
  · rw [h.event]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (sum_le_sum (s := fiber A (Icc l u) y) fun x _ =>
      prod_le_prod (s := univ) (fun i _ => (p i).nonneg (x i)) (fun i _ => b i (x i))) ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => prod_nonneg (fun i _ => pos _ _))
    apply filter_subset_filter
    refine Icc_subset_Icc le_rfl (fun i => ?_)
    have := hN i
    change u i ≤ e i
    unfold e; split <;> omega
  · apply sum_le_sum
    intro t _
    apply prod_le_prod (fun i _ => norm_nonneg _)
    intro i _
    by_cases hi : i ∈ J
    · have pn := pos i 0
      simp only [w,hi,if_true] at pn
      simp only [cover,e,w,hi,if_true,← mul_sum,boxChar,block]
      split <;> simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pn,mul_zero,norm_zero,le_refl]
    · simp only [cover,e,w,hi,if_false,phi,le_refl]

end Mass.Flat
