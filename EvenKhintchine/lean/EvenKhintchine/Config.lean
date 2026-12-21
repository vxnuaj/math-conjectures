import EvenKhintchine.Ratio
import EvenKhintchine.Even

noncomputable section
namespace EK.Transition
open Real Finset
variable {m n : ℕ}

def padCost (a : Fin (m+1) → ℝ) := univ.inf' univ_nonempty fun j => cost a (pad j)

/-- The deficit at each candidate is charged against its own distance. -/
def SplitGap (m : ℕ) (c p : ℝ) : Prop :=
  ∀ a : Fin (m+1) → ℝ, ∑ i, a i ^ 2 = 1 → moment a p ≤
    max (moment (flat (m+1)) p - (p-2)*(c*cost a (flat (m+1))))
        (moment (flat m) p - (p-2)*(c*padCost a))

theorem SplitGap.gap {p c : ℝ} (h : SplitGap m c p) (hp : 2 < p) (hc : 0 ≤ c) : Gap m c p := by
  intro a ha
  rw [← le_sub_iff_add_le,Best]
  refine (h a ha).trans (max_le ?_ ?_)
  · exact sub_le_sub (le_max_left ..) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc) (sub_nonneg.mpr hp.le))
  · exact sub_le_sub (le_max_right ..) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc) (sub_nonneg.mpr hp.le))

structure Config (m : ℕ) where
  v : Fin (m+1) → ℝ
  unit : ∑ i, v i^2 = 1

namespace Config
variable (x : Config m)

def F := (↑(m+1:ℕ):ℝ)^2 * cost x.v (flat (m+1))
def G := (↑(m+1:ℕ):ℝ)^2 * padCost x.v

theorem F_nn : 0 ≤ x.F := mul_nonneg (sq_nonneg _) (cost_nonneg ..)
theorem G_nn : 0 ≤ x.G :=
  mul_nonneg (sq_nonneg _) (le_inf' _ _ fun _ _ => cost_nonneg ..)

private theorem balanced {a : Fin n → ℝ} {e : ℝ}
    (h : e^2 + (∑ i,(1+a i)^2) = (n:ℝ)) :
    (∑ i,a i) = -(mass a + e^2)/2 := by
  simp only [add_sq,one_pow, mul_one, sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  unfold mass;linarith only [h]

def full : Pattern (m+1) where
  d := offset x.v
  e := 0
  balance := by
    apply balanced
    simp only [offset,add_sub_cancel,mul_pow,sq_abs,← mul_sum,x.unit,
      sq_sqrt (Nat.cast_nonneg _)]
    ring

def near (j : Fin (m+1)) : Pattern m where
  d := fun i => √m * |x.v (j.succAbove i)| - 1
  e := √m * |x.v j|
  balance := by
    apply balanced
    have hu := x.unit
    rw [Fin.sum_univ_succAbove _ j] at hu
    simp only [add_sub_cancel,mul_pow,sq_abs,← mul_sum,sq_sqrt (Nat.cast_nonneg _),← mul_add,hu,
      mul_one]

private theorem cos_mod (x s t : ℝ) : cos (x*(s*t)) = cos (s*|x| * t) := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h];ring_nf
  rw [abs_of_nonpos h,show s*(-x)*t=-(x*(s*t)) by ring,cos_neg]

theorem full_model : x.full.model x.v := by
  refine ⟨x.unit,fun u => ?_⟩
  simp only [Pattern.P,full,offset,add_sub_cancel,zero_mul,cos_zero,one_mul,cf]
  exact prod_congr rfl fun _ _ => cos_mod ..

theorem near_model (j : Fin (m+1)) : (x.near j).model x.v := by
  refine ⟨x.unit,fun u => ?_⟩
  rw [cf,Fin.prod_univ_succAbove _ j]
  simp only [Pattern.P,near,add_sub_cancel,cos_mod]

theorem full_e : x.full.e = 0 := rfl
theorem full_C : x.full.C = quartic (offset x.v) := by simp [Pattern.C,full]
theorem full_w : x.full.w = mass (offset x.v) := by simp [Pattern.w,full]

theorem admissible (i : Fin (m+1)) : -1 ≤ offset x.v i := by unfold offset;simp;positivity

theorem wC : x.full.w ≤ x.full.C := by
  rw [full_w,full_C];exact mass_le_quartic _ x.admissible

theorem FC : x.F ≤ 2*x.full.C := by rw [full_C];exact flat_cost_le x.v

theorem F_near (hw : x.full.w ≤ 1) : x.F ≤ 20*x.full.w := by
  linarith only [x.FC,x.full.C_upper hw]

theorem full_C_near :
    |x.full.C - 4*x.full.w| ≤ (4*√x.full.w + x.full.w)*x.full.w := by
  have hb (i : Fin (m+1)) :
      |x.full.d i^2*(2+x.full.d i)^2 - 4*x.full.d i^2| ≤
        (4*√x.full.w+x.full.w)*x.full.d i^2 := by
    have hi := x.full.w_i i
    have hj : |x.full.d i| ≤ √x.full.w := by rw [← sqrt_sq_eq_abs];exact sqrt_le_sqrt hi
    rw [show x.full.d i^2*(2+x.full.d i)^2 - 4*x.full.d i^2 =
      (4*x.full.d i + x.full.d i^2)*x.full.d i^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg (x.full.d i))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg (x.full.d i))]
    linarith only [hi,hj]
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => hb i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hh
  simpa [Pattern.C,Pattern.w,full_e,quartic,mass] using hh
end Config
end EK.Transition
