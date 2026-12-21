import Mathlib.Data.Nat.Choose.Central
import RayFormula
noncomputable section
open Finset Real
namespace Mass.Bits

def step (a : ℕ) := ((a:ℝ)+1)^a / (a:ℝ)^a

theorem selfPowPos (a : ℕ) : 0 < (a:ℝ)^a := by
  cases a with
  | zero => norm_num
  | succ _ => positivity

theorem stepMono : Monotone step := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases z : k = 0
  · norm_num [z,step]
  have pos : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  let a := (k:ℝ)+1
  have ap : 0 < a := by unfold a; positivity
  have h : -2 ≤ -(1/a^2) := by
    rw [le_neg,div_le_iff₀ (by positivity)]
    unfold a
    nlinarith
  have e : 1 ≤ (1 + (k:ℝ)*(-(1/a^2))) * ((a+1)/a) := by
    field_simp
    unfold a
    nlinarith
  have le := e.trans (mul_le_mul_of_nonneg_right (one_add_mul_le_pow h k)
    (by positivity : 0 ≤ (a+1)/a))
  have eq : 1 + -(1/a^2) = ((a+1)*k)/a^2 := by
    field_simp; unfold a; ring
  rw [eq,div_pow,mul_pow,show (a^2)^k = a^k * a^k by rw [pow_right_comm,sq]] at le
  unfold step
  rw [Nat.cast_add,Nat.cast_one]
  change a^k / (k:ℝ)^k ≤ (a+1)^(k+1) / a^(k+1)
  rw [pow_succ,pow_succ]
  field_simp at le ⊢
  linarith

/-- The mean atom of a binomial with a successes and b failures. -/
def mass (a b : ℕ) : ℝ :=
  ((a+b).choose a : ℝ) * (a:ℝ)^a * (b:ℝ)^b / ((a:ℝ)+b)^(a+b)

theorem symm (a b : ℕ) : mass a b = mass b a := by
  unfold mass
  rw [Nat.choose_symm_of_eq_add (show a+b = a+b from rfl),Nat.add_comm a b,
    add_comm (a:ℝ),mul_right_comm]

theorem massNN (a b : ℕ) : 0 ≤ mass a b := by unfold mass; positivity

theorem balance (a b : ℕ) (h : a ≤ b) : mass (a+1) b ≤ mass a (b+1) := by
  have e := stepMono h
  rw [step,step,div_le_div_iff₀ (selfPowPos a) (selfPowPos b)] at e
  have m := Nat.choose_succ_right_eq (a+b+1) a
  rw [show a+b+1-a = b+1 by omega] at m
  have c : ((a+b+1).choose (a+1):ℝ) * ((a:ℝ)+1) =
      ((a+b+1).choose a:ℝ) * ((b:ℝ)+1) := by exact_mod_cast m
  unfold mass
  rw [show a+1+b = a+b+1 by omega,show a+(b+1) = a+b+1 by omega,
    Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,
    show (a:ℝ)+1+b = a+(b+1:ℝ) by ring,pow_succ,pow_succ ((b:ℝ)+1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ((a+b+1).choose (a+1):ℝ) * ((a:ℝ)+1) * (((a:ℝ)+1)^a * (b:ℝ)^b) := by ring
    _ ≤ _ := by
      rw [c]
      exact (mul_le_mul_of_nonneg_left e (by positivity :
        0 ≤ ((a+b+1).choose a:ℝ) * ((b:ℝ)+1))).trans_eq (by ring)

theorem near (a b : ℕ) :
    ∃ i j, i+j = a+b ∧ (j = i ∨ j = i+1) ∧ mass i j ≤ mass a b := by
  induction h : (a-b)+(b-a) using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    by_cases le : a+1 < b
    · obtain ⟨i,j,e,s,d⟩ := ih _ (show ((a+1)-(b-1))+((b-1)-(a+1)) < m by omega)
        (a+1) (b-1) rfl
      exact ⟨i,j,by omega,s,d.trans ((balance a (b-1) (by omega)).trans_eq (by rw [Nat.sub_add_cancel (by omega)]))⟩
    by_cases ge : b+1 < a
    · obtain ⟨i,j,e,s,d⟩ := ih _ (show ((b+1)-(a-1))+((a-1)-(b+1)) < m by omega)
        (b+1) (a-1) rfl
      rw [symm a b]
      exact ⟨i,j,by omega,s,d.trans ((balance b (a-1) (by omega)).trans_eq (by rw [Nat.sub_add_cancel (by omega)]))⟩
    rcases le_total a b with g|g
    · exact ⟨a,b,rfl,by omega,le_rfl⟩
    exact ⟨b,a,by omega,by omega,(symm b a).le⟩
end Mass.Bits
