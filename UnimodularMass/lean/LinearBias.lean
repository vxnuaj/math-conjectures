import StepCosts
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Bridge
variable {n : ℕ} {α : Type} {B : Finset α} {p : α → ℝ} {X : α → Param n}
  {u : Param n}

def bias (p : α → ℝ) (X : α → Param n) (u : Param n) (i : α) :=
  p i * (1 - u ⬝ᵥ X i)

theorem admissible (d : Draw B p X) (hu : n * len u < 1) (i : α) (hi : i ∈ B) :
    -1 < u ⬝ᵥ X i ∧ u ⬝ᵥ X i < 1 := by
  have t := (cauchy u (X i)).trans (mul_le_mul_of_nonneg_left (d.bound _ hi) (lenNN _))
  constructor <;> nlinarith

theorem dominated (d : Draw B p X) (hu : n * len u < 1) (i : α) (hi : i ∈ B) :
    bias p X u i ≤ 2 * p i := by
  rw [bias,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [(admissible d hu i hi).1]) (d.law.nn _)

theorem cancel (d : Draw B p X) (u : Param n) : ∑ i ∈ B, p i * (u ⬝ᵥ X i) = 0 := by
  have e := congrArg (fun z => u ⬝ᵥ z) d.zero
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using e

theorem shifted (d : Draw B p X) (hu : n * len u < 1) : OnSet B (bias p X u) := by
  refine ⟨fun i => ?_,fun i hi => by simp [bias,d.law.off i hi],?_⟩
  · by_cases hi : i ∈ B
    · exact mul_nonneg (d.law.nn _) (sub_nonneg.mpr (admissible d hu i hi).2.le)
    simp [bias,d.law.off i hi]
  simp only [bias,mul_sub,mul_one,sum_sub_distrib,d.law.norm,cancel d,sub_zero]

theorem correction (d : Draw B p X) (u : Param n) :
    ∑ i ∈ B, bias p X u i • X i = -(cov B p X *ᵥ u) := by
  simp only [bias,mul_sub,mul_one,sub_smul,sum_sub_distrib,d.zero,zero_sub,covAction]

theorem localCost (d : Draw B p X) (u : Param n) :
    ∑ i ∈ B, bias p X u i * (u ⬝ᵥ X i) = -quad (cov B p X) u := by
  have e := congrArg (fun z => u ⬝ᵥ z) (correction d u)
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_neg,quad] using e

theorem tangent {a z r : ℝ} (ha : 0 < a) (hz : 0 < z) (hr : r < 1) :
    (1-r)*(log a - log z + r + 1) ≤ a/z := by
  have p : 0 < 1-r := by linarith
  have e := log_le_sub_one_of_pos p
  rw [← le_div_iff₀' p]
  have l := log_le_sub_one_of_pos (div_pos (div_pos ha hz) p)
  rw [log_div (div_pos ha hz).ne' p.ne',log_div ha.ne' hz.ne'] at l
  linarith only [e,l]

theorem variational (d : Draw B p X) (hu : n * len u < 1)
    {F : α → ℝ} (hf : ∀ i ∈ B, 1 ≤ F i) :
    (∑ i ∈ B, bias p X u i * log (F i)) - quad (cov B p X) u ≤
      log (∑ i ∈ B, p i * F i) := by
  let Z := ∑ i ∈ B, p i * F i
  have pos : 0 < Z := zero_lt_one.trans_le (d.law.norm.ge.trans
    (sum_le_sum fun i hi => le_mul_of_one_le_right (d.law.nn i) (hf i hi)))
  have a := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (tangent (zero_lt_one.trans_le (hf i hi)) pos (admissible d hu i hi).2) (d.law.nn i)
  simp only [← mul_assoc,← mul_div_assoc,← sum_div] at a
  rw [show (∑ i ∈ B, p i * F i) = Z from rfl,div_self pos.ne'] at a
  change ∑ i ∈ B, bias p X u i * (log (F i) - log Z + u ⬝ᵥ X i + 1) ≤ 1 at a
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,
    localCost d,(shifted d hu).norm] at a
  change _ ≤ log Z
  linarith
end Mass.Bridge
