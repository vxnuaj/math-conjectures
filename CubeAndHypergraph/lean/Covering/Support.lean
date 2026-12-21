import Covering.Discount

/-! A quantitative supporting exponential for a power sum.
The proof retains one original edge per marked size-two image. -/
open Real Finset
noncomputable section
namespace Covers.Product.Column
open Tilt

lemma tangent_exp (x y : ℝ) :
    (exp (x/2)-exp (y/2))^2 ≤ exp x - exp y - exp y * (x-y) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((x-y)/2)) (exp_pos y).le
  rw [← exp_add,show y+(x-y)/2=x/2+y/2 by ring,exp_add] at h
  have e (a : ℝ) : exp (a/2) ^ 2 = exp a := by
    rw [sq,← exp_add,add_halves]
  nlinarith only [h,e x,e y]

variable {J : Type} [Fintype J] (g : J → ℝ)
def slope (a : ℝ) := (∑ j, exp ((a-1)*g j) * g j) / Z g a

def remainderSq (a z v y : ℝ) :=
  (exp (((z-1)*y)/2) - v * exp (((a-1)*y)/2))^2

variable [Nonempty J]

theorem support (a z : ℝ) :
    (∑ j, remainderSq a z (exp ((slope g a*(z-a))/2)) (g j)) ≤
      Z g z - exp (slope g a*(z-a)) * Z g a := by
  let t := slope g a
  let h := t * (z-a)
  have cancel : (∑ j, exp ((a-1)*g j)*(g j-t)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (Z_pos g a).ne').symm
  have step (y : ℝ) : remainderSq a z (exp (h/2)) y ≤
      exp ((z-1)*y) - exp h * exp ((a-1)*y) -
        exp h * (z-a) * (exp ((a-1)*y)*(y-t)) := by
    have hh := tangent_exp ((z-1)*y) (h+(a-1)*y)
    rw [add_div,exp_add (h/2),exp_add h,
      show (z-1)*y - (h+(a-1)*y) = (z-a)*(y-t) by unfold h; ring] at hh
    refine le_trans hh (le_of_eq ?_)
    ring
  refine (sum_le_sum (s := univ) fun j _ => step (g j)).trans ?_
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,cancel,mul_zero,sub_zero]
  exact le_rfl

def curve (z : ℝ) := exp (((z-1)*log 2)/2)

lemma curve_strict : StrictMono curve := by
  intro s t h
  exact exp_lt_exp.mpr (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_right h _) (log_pos (by norm_num))) (by norm_num))

lemma curve_cont : Continuous curve := by unfold curve; fun_prop

lemma two_term {a : ℝ} (ha : a ≤ 1) (z v : ℝ) :
    (curve z - curve a)^2 ≤
      2*(remainderSq a z v 0 + remainderSq a z v (log 2)) := by
  have hp : curve a ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (log_nonneg (by norm_num))) (by norm_num))
  have hq : 0 < curve a := exp_pos _
  have he : (curve a)^2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_right he (sq_nonneg (1-v))
  have h0 : remainderSq a z v 0 = (1-v)^2 := by simp [remainderSq]
  rw [h0]
  change _ ≤ 2 * (_ + (curve z - v * curve a)^2)
  nlinarith only [h,sq_nonneg ((curve z - v*curve a) + (1-v)*curve a)]

omit [Nonempty J] in
lemma retained {N : ℕ} (b : Fin N → J) (hi : Function.Injective b) {y : ℝ}
    (hy : ∀ i, g (b i) = y) (a z v : ℝ) :
    N * remainderSq a z v y ≤ ∑ j, remainderSq a z v (g j) := by
  classical
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => remainderSq a z v (g j))
    (subset_univ (univ.image b)) (fun _ _ _ => sq_nonneg _)
  rwa [sum_image hi.injOn,show (fun i => remainderSq a z v (g (b i))) =
    (fun _ => remainderSq a z v y) from funext fun i => by rw [hy],
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh

theorem support_gap {N : ℕ} (j k : Fin N → J)
    (hj : Function.Injective j) (hk : Function.Injective k)
    (h0 : ∀ i, g (j i) = 0) (h2 : ∀ i, g (k i) = log 2)
    {a : ℝ} (ha : a ≤ 1) (z : ℝ) :
    N * (curve z - curve a)^2 ≤
      4 * (Z g z - exp (slope g a*(z-a)) * Z g a) := by
  let v := exp ((slope g a*(z-a))/2)
  have h := mul_le_mul_of_nonneg_left (two_term ha z v) (Nat.cast_nonneg N)
  linarith only [h,(retained g j hj h0 a z v).trans (support g a z),
    (retained g k hk h2 a z v).trans (support g a z)]

theorem slope_mem {L : ℝ} (h : ∀ j, g j ∈ Set.Icc 0 L)
    (j k : J) (hj : g j = 0) (hk : g k = log 2) (a : ℝ) :
    slope g a ∈ Set.Ioo 0 L := by
  have h2 : 0 < g k := hk.symm ▸ (log_pos (by norm_num : (1:ℝ) < 2))
  have hL := h2.trans_le (h k).2
  constructor
  · exact div_pos (sum_pos' (fun i _ => mul_nonneg (exp_pos _).le (h i).1)
      ⟨k,mem_univ k,mul_pos (exp_pos _) h2⟩) (Z_pos g a)
  rw [slope,div_lt_iff₀ (Z_pos g _),mul_comm,Z,sum_mul]
  exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (exp_pos _).le)
    ⟨j,mem_univ j,mul_lt_mul_of_pos_left (hj.trans_lt hL) (exp_pos _)⟩

end Covers.Product.Column
