import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open Finset Filter Topology
namespace EK
variable {n : ℕ}

def sign (b : Bool) : ℝ := if b then 1 else -1

def value (a : Fin n → ℝ) (b : Fin n → Bool) := ∑ i, a i * sign (b i)

def moment (a : Fin n → ℝ) (p : ℝ) := (∑ b, |value a b| ^ p) / 2^n

def entropy (a : Fin n → ℝ) := (∑ b, value a b ^ 2 * Real.log |value a b|) / 2^n

def flat (n : ℕ) : Fin n → ℝ := fun _ => 1 / Real.sqrt n

def IsFlat (a : Fin n → ℝ) := ∀ i, |a i| = 1 / Real.sqrt n

def defect (a : Fin n → ℝ) := ∑ i, (a i ^ 2 - 1 / (n : ℝ)) ^ 2

def Sharp (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
    moment a p ≤ moment (flat n) p ∧ (moment a p = moment (flat n) p ↔ IsFlat a)

def Stability (n : ℕ) (p : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∑ i, a i ^ 2 = 1 →
    moment a p + (p-2) * (defect a / 10000) ≤ moment (flat n) p

def EvenClaim : Prop := ∀ n : ℕ, 0 < n → Even n → ∀ p : ℝ, 2 < p → p < 3 → Sharp n p

def flip (c : Fin n → Prop) [DecidablePred c] : Equiv.Perm (Fin n → Bool) :=
  let f := fun (b : Fin n → Bool) i => if c i then !(b i) else b i
  have h : Function.Involutive f := by
    intro b
    funext i
    by_cases hc : c i <;> simp [f,hc]
  ⟨f, f, h, h⟩

theorem flat_eq {a : Fin n → ℝ} (h : IsFlat a) (p : ℝ) :
    moment a p = moment (flat n) p := by
  unfold moment
  congr 1
  apply Fintype.sum_equiv (flip (fun i => a i < 0))
  intro b
  suffices value a b = value (flat n) (flip (fun i => a i < 0) b) by rw [this]
  apply sum_congr rfl
  intro i _
  unfold flat
  rw [← h i]
  by_cases hi : a i < 0
  · cases hb : b i <;> simp [flip, sign, hi, hb, abs_of_neg hi]
  · simp [flip, hi, abs_of_nonneg (le_of_not_gt hi)]

theorem defect_zero (a : Fin n → ℝ) : defect a = 0 ↔ IsFlat a := by
  unfold defect IsFlat
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  apply forall_congr'
  intro i
  constructor
  · intro h
    rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_div (by norm_num), Real.sqrt_one]
  · intro h
    rw [← sq_abs, h, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem sharp_of_stability {p : ℝ} (hp : 2 < p) (h : Stability n p) : Sharp n p := by
  intro a ha
  have hd : 0 ≤ defect a := sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := h a ha
  have h2 : 0 < p-2 := by linarith
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) h1, ?_, fun hf => flat_eq hf p⟩
  intro he
  rw [← defect_zero]
  by_contra hne
  have hpos := lt_of_le_of_ne hd (Ne.symm hne)
  have : 0 < (p-2)*(defect a/10000) := by positivity
  linarith

private theorem orthogonal (a : Fin n → ℝ) (i j : Fin n) :
    (∑ b : Fin n → Bool, (a i * sign (b i)) * (a j * sign (b j))) =
    if i = j then (2:ℝ)^n * a i ^ 2 else 0 := by
  split_ifs with h
  · subst j
    have hh (b : Fin n → Bool) : a i * sign (b i) * (a i * sign (b i)) = a i ^ 2 := by
      cases hb : b i <;> simp [sign, sq]
    simp [hh]
  · let f := fun (b : Fin n → Bool) => a i * sign (b i) * (a j * sign (b j))
    have hh : ∑ b, f b = ∑ b, -f b := by
      apply Fintype.sum_equiv (flip (fun k => i = k))
      intro b
      cases hb : b i <;> cases hj : b j <;> simp [f, flip, sign, h, hb, hj]
    rw [sum_neg_distrib] at hh
    change ∑ b, f b = 0
    linarith

theorem second (a : Fin n → ℝ) : moment a 2 = ∑ i, a i ^ 2 := by
  unfold moment value
  simp only [Real.rpow_two, sq_abs]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [1, 2, i]
    rw [sum_comm]
  simp only [orthogonal, sum_ite_eq', mem_univ, if_true]
  rw [← mul_sum, mul_div_cancel_left₀ _ (by positivity)]
  simp [sq]

private theorem deriv_term (x : ℝ) :
    HasDerivAt (fun p : ℝ => |x| ^ p) (x ^ 2 * Real.log |x|) 2 := by
  by_cases h : x = 0
  · subst x
    simp only [abs_zero, pow_two, zero_mul]
    apply (hasDerivAt_const (2:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 2 by norm_num)] with p hp
    exact Real.zero_rpow (ne_of_gt hp)
  · simpa [Real.rpow_two, mul_comm] using
      HasDerivAt.const_rpow (abs_pos.mpr h) (hasDerivAt_id' (2:ℝ))

theorem deriv_moment (a : Fin n → ℝ) : HasDerivAt (moment a) (entropy a) 2 :=
  (HasDerivAt.fun_sum (u := univ) (fun b _ => deriv_term (value a b))).div_const _

theorem endpoint {a b : Fin n → ℝ} (h : ∑ i, a i ^ 2 = ∑ i, b i ^ 2) (c : ℝ)
    (hm : ∀ p : ℝ, 2 < p → p < 3 → moment a p + (p-2)*c ≤ moment b p) :
    entropy a + c ≤ entropy b := by
  have hd := (deriv_moment a).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const c)
  rw [one_mul] at hd
  apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right (deriv_moment b).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  simp only [smul_eq_mul, Pi.add_apply, sub_self, zero_mul, add_zero, second, h]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hm (2+t) (by linarith) (by linarith)) le_rfl) (by positivity)

end EK
