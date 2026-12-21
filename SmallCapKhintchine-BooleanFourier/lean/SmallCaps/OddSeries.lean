import SmallCaps.SwitchExact
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v : ℝ}

/-! Partition functions for a half-integer discrete Gaussian and its dual. -/
def oddIdx (n : ℕ) := 2*n+1
def evenIdx (n : ℕ) := 2*n+2

theorem odd_inj : Function.Injective oddIdx := by
  intro i j h
  unfold oddIdx at h
  omega

theorem even_inj : Function.Injective evenIdx := by
  intro i j h
  unfold evenIdx at h
  omega

def term (k : ℕ) (a : ℝ) (n : ℕ) := ((n:ℝ)^2)^k*exp (-a*(n:ℝ)^2)
def seriesAt (p : ℕ → ℕ) (k : ℕ) (a : ℝ) := ∑' j, term k a (p j)
abbrev part := seriesAt oddIdx
abbrev dual := seriesAt evenIdx

theorem term_nonneg (k : ℕ) (a : ℝ) (n : ℕ) : 0 ≤ term k a n := by
  unfold term
  positivity

theorem terms {p : ℕ → ℕ} (hp : Function.Injective p) (k : ℕ) (ha : 0 < a) :
    Summable (fun j => term k a (p j)) := by
  suffices Summable (term k a) from this.comp_injective hp
  apply Summable.of_nonneg_of_le (term_nonneg _ _) _
    (summable_pow_mul_exp_neg_nat_mul (2*k) ha)
  intro n
  have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  rw [term,pow_mul]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (by linarith))) (by positivity)

theorem term_deriv (k : ℕ) (a : ℝ) (n : ℕ) :
    HasDerivAt (fun b => term k b n) (-term (k+1) a n) a := by
  have he := (((hasDerivAt_id' a).fun_neg.mul_const ((n:ℝ)^2)).exp).const_mul
    (((n:ℝ)^2)^k)
  convert he using 1 <;> try rfl
  unfold term
  rw [pow_succ]
  ring

theorem series_deriv {p : ℕ → ℕ} (hp : Function.Injective p) (k : ℕ) (ha : 0 < a) :
    HasDerivAt (seriesAt p k) (-seriesAt p (k+1) a) a := by
  have h : a ∈ Set.Ioi (a/2) := by simp; linarith
  have hu : 0 < a/2 := by positivity
  have he := hasDerivAt_tsum_of_isPreconnected (g := fun n b => term k b (p n))
    (g' := fun n b => -term (k+1) b (p n))
    (terms hp (k+1) hu) isOpen_Ioi isPreconnected_Ioi
    (fun j b _ => term_deriv _ _ _) (by
      intro j b hb
      rw [norm_neg,Real.norm_of_nonneg (term_nonneg _ _ _)]
      unfold term
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (Set.mem_Ioi.mp hb).le)
          (sq_nonneg _))) (by positivity)) h (terms hp k ha) h
  rwa [tsum_neg] at he

theorem part_pos (k : ℕ) (ha : 0 < a) : 0 < part k a := by
  apply lt_of_lt_of_le _ ((terms odd_inj k ha).le_tsum 0 (fun j _ => term_nonneg _ _ _))
  simp [term,oddIdx,exp_pos]

theorem part_ge (ha : 0 < a) : part 0 a ≤ part 1 a := by
  apply (terms odd_inj 0 ha).tsum_le_tsum _ (terms odd_inj 1 ha)
  intro j
  unfold term
  rw [pow_zero,pow_one]
  exact mul_le_mul_of_nonneg_right (by
    have h : 1 ≤ (oddIdx j:ℝ) := by exact_mod_cast (by unfold oddIdx; omega : 1 ≤ oddIdx j)
    nlinarith) (exp_pos _).le

end SmallCaps.OddLaw

