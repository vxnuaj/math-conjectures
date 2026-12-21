import Covering.ColumnFibers

/-! The power-sum differences in a column construction. -/
open Finset Real
noncomputable section
namespace Covers.Product.Column
open Tilt Classical

def X (z : ℝ) := exp (z*log 2)

lemma X_strict : StrictMono X := fun _ _ h =>
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (log_pos (by norm_num)))

lemma X_lt {z : ℝ} (hz : z < 1) : X z < 2 := by
  simpa [X,exp_log] using X_strict hz

lemma X_cont : Continuous X := by unfold X; fun_prop

lemma atom (z : ℝ) (m : ℕ) (hm : 0 < m) :
    (m:ℝ) * exp ((z-1) * log m) = exp (z * log m) := by
  have he := exp_log (show 0 < (m:ℝ) by positivity)
  calc
    _ = exp (log m) * exp ((z-1) * log m) := by rw [he]
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma atom_pow (z : ℝ) (k : ℕ) : exp (z*log ((2:ℝ)^k)) = X z ^ k := by
  rw [log_pow,mul_left_comm,exp_nat_mul,X]

variable {I C : Type} [DecidableEq I] [DecidableEq C] [Fintype I] [Fintype C]
    (e : I → ℕ) (L : I → C)

def series (c : C) (x : ℝ) := ∑ i, if L i = c then x^e i else 0

lemma pair_contribution (z : ℝ) (c : C) (i : I) :
    (∑ j : Fin (2 ^ e i), ∑ k : Bool, exp ((z-1) *
      logMultiplicity (graph e L) (color e c) (.inl (⟨i,j⟩,k)))) =
      2 * X z ^ e i - (2-X z) * (if L i = c then X z ^ e i else 0) := by
  have hc (t : Fin (2 ^ e i)) (b : Bool) : logMultiplicity (graph e L) (color e c) (.inl (⟨i,t⟩,b)) =
      log ((2^e i * (if L i = c then 2 else 1) : ℕ) : ℝ) := by
    change log (counts (graph e L) (color e c) (.inl (⟨i,t⟩,b))) = _
    rw [key_card]
  simp only [hc,sum_const,card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    ← mul_assoc,← Nat.cast_mul]
  by_cases h : L i = c
  · rw [if_pos h,if_pos h, ← pow_succ,atom _ _ (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      atom_pow,pow_succ]
    ring
  rw [if_neg h,if_neg h,mul_one,Nat.cast_mul,mul_comm _ ((2:ℕ):ℝ),mul_assoc,
    atom _ _ (by positivity),Nat.cast_pow,Nat.cast_ofNat,atom_pow]
  ring

lemma total (z : ℝ) (c d : C) :
    Z (logMultiplicity (graph e L) (color e c)) z =
      (∑ S : Aux e C, exp ((z-1)*logMultiplicity (graph e L) (color e d) (.inr S))) +
      (∑ i, 2 * X z ^ e i) - (2-X z) * series e L c (X z) := by
  rw [Z,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  simp_rw [pair_contribution,aux_equal e L c d]
  rw [sum_sub_distrib,series,mul_sum]
  ring

theorem difference (z : ℝ) (c d : C) :
    Z (logMultiplicity (graph e L) (color e c)) z -
      Z (logMultiplicity (graph e L) (color e d)) z =
      (2-X z) * (series e L d (X z) - series e L c (X z)) := by
  rw [total e L z c d,total e L z d d]
  ring

end Covers.Product.Column
