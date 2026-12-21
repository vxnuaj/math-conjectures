import SmallBall
import AssignmentCapacity
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n m : ℕ} {α : Type} [Fintype α] {p : α → ℝ} {X : α → Param n}

def mean (p : α → ℝ) (X : α → Param n) := ∑ i, p i • X i

def centered (p : α → ℝ) (X : α → Param n) := fun i => X i - mean p X

def width (X : α → Param n) := ∀ i j k, |X i k - X j k| ≤ 1

theorem meanApply (p : α → ℝ) (X : α → Param n) (k : Fin n) :
    mean p X k = ∑ i, p i * X i k := by simp [mean,Finset.sum_apply]

theorem centeredMean (hp : OnSet univ p) (X : α → Param n) :
    mean p (centered p X) = 0 := by
  simp only [mean,centered,smul_sub,sum_sub_distrib,← Finset.sum_smul,hp.norm,one_smul,sub_self]

theorem widthCenter (w : width X) (p : α → ℝ) : width (centered p X) := by
  intro i j k
  simp only [centered,Pi.sub_apply,sub_sub_sub_cancel_right,w i j k]

theorem draw (hp : OnSet univ p) (w : width X) : Draw univ p (centered p X) := by
  refine ⟨hp,centeredMean hp X,fun i _ => ?_⟩
  have one (k : Fin n) : |centered p X i k| ≤ 1 := by
    have e : centered p X i k = ∑ j, p j * (X i k - X j k) := by
      simp only [centered,Pi.sub_apply,meanApply,mul_sub,sum_sub_distrib,← sum_mul,hp.norm,one_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hp.norm.le)
    intro j _
    rw [abs_mul,abs_of_nonneg (hp.nn _)]
    exact mul_le_of_le_one_right (hp.nn _) (w _ _ _)
  rw [lenSum]
  refine le_trans (b := ∑ _ : Fin n, (1:ℝ)) (sum_le_sum fun k _ => ?_) (by simp)
  simpa using pow_le_pow_left₀ (abs_nonneg _) (one k) 2

def factor (μ : ℝ) (X : α → Param n) (g : α → ℝ) (a : Param n) (i : α) :=
  exp (g i - 2*μ*(a ⬝ᵥ X i))

def part (μ : ℝ) (X : α → Param n) (g : α → ℝ) (a : Param n) :=
  ∑ i, factor μ X g a i

def tilted (μ : ℝ) (X : α → Param n) (g : α → ℝ) (a : Param n) (i : α) :=
  factor μ X g a i / part μ X g a

variable [Nonempty α]

theorem partPos (μ : ℝ) (X : α → Param n) (g : α → ℝ) (a : Param n) :
    0 < part μ X g a := sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem tiltedLaw (μ : ℝ) (X : α → Param n) (g : α → ℝ) (a : Param n) :
    OnSet univ (tilted μ X g a) := by
  refine ⟨fun _ => div_nonneg (exp_pos _).le (partPos _ _ _ _).le,by simp,?_⟩
  simp only [tilted,← sum_div]
  exact div_self (partPos μ X g a).ne'

omit [Nonempty α] in
theorem slot (hp : OnSet univ p) (h : mean p X = 0)
    (μ : ℝ) (g : α → ℝ) (a : Param n) :
    Hfin univ p + ∑ i, g i * p i ≤ log (part μ X g a) := by
  have e := Info.variational (W := factor μ X g a) hp (fun _ _ => exp_pos _)
  have z : ∑ i, (a ⬝ᵥ X i) * p i = 0 := by
    simpa only [mean,dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero,mul_comm (p _)] using
      congrArg (a ⬝ᵥ ·) h
  simpa only [part,factor,log_exp,sub_mul,mul_assoc (2*μ),sum_sub_distrib,← mul_sum,z,
    mul_zero,sub_zero] using e
end Mass.Bridge
