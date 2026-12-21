import Covering.Expose

/-! If one branch is optimal at two distinct tilts for the same rate,
then every edge log multiplicity is that rate. -/
open Real Finset
noncomputable section
namespace Covers.Product
open Tilt

lemma exp_mid (x y : ℝ) : 2 * exp ((x+y)/2) ≤ exp x + exp y ∧
    (x ≠ y → 2 * exp ((x+y)/2) < exp x + exp y) := by
  have he (a : ℝ) : (exp (a/2))^2 = exp a := by rw [sq,← exp_add,add_halves]
  rw [add_div,exp_add]
  constructor
  · nlinarith only [he x, he y, sq_nonneg (exp (x/2)-exp (y/2))]
  intro h
  have h' : exp (x/2) - exp (y/2) ≠ 0 :=
    sub_ne_zero.mpr (exp_injective.ne (by intro e; apply h; linarith))
  nlinarith only [he x,he y,sq_pos_of_ne_zero h']

variable {W J : Type} [Fintype J] [DecidableEq W] [Nonempty J]
    (G : J → Finset W) (t : ℝ) (f : W → W)

def lineValue (x : ℝ) (j : J) := (x-1) * logMultiplicity G f j - x*t

lemma exp_objective (z : ℝ) :
    exp (objective G t f z) = ∑ j, exp (lineValue G t f z j) := by
  rw [objective,exp_sub,exp_log (Z_pos ..),Z,sum_div]
  exact sum_congr rfl fun _ _ => (exp_sub ..).symm

variable [Fintype W] {G t f}

theorem flat_piece {a b : ℝ} (hf : proper G f) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hab : a < b)
    (he : objective G t f a = rate G t) (he' : objective G t f b = rate G t) :
    ∀ j, logMultiplicity G f j = t := by
  intro j
  by_contra hn
  let L := lineValue G t f
  have hx (i) : L ((a+b)/2) i = (L a i + L b i)/2 := by
    unfold L lineValue
    ring
  have hj : L a j ≠ L b j := by
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr hab.ne) (sub_ne_zero.mpr hn)
    unfold L lineValue at h
    linarith
  have ht : 2*exp (objective G t f ((a+b)/2)) <
      exp (objective G t f a) + exp (objective G t f b) := by
    rw [exp_objective,exp_objective,exp_objective,mul_sum,← sum_add_distrib]
    apply sum_lt_sum
    · intro i _
      change 2 * exp (L _ i) ≤ _
      rw [hx]
      exact (exp_mid ..).1
    exact ⟨j,mem_univ _,by change 2 * exp (L _ j) < _; rw [hx]; exact (exp_mid ..).2 hj⟩
  rw [he,he'] at ht
  have hs : (a+b)/2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [ha.1],by linarith [hb.2]⟩
  linarith [exp_le_exp.mpr ((rate_spec G t).2 f hf _ hs)]

lemma flat_all {a : ℝ} (hf : proper G f) (he : objective G t f a = rate G t)
    (ht : ∀ j, logMultiplicity G f j = t) (u) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    optimal G t u := by
  refine ⟨hu,f,hf,?_⟩
  rw [← he, ← exp_injective.eq_iff,exp_objective,exp_objective]
  refine sum_congr rfl fun i _ => ?_
  rw [lineValue,lineValue,ht]
  ring_nf

end Covers.Product
