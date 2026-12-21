/- Scope of single-cap failures, including the withdrawn local regime. -/
import Msverify.K3.Core.SingleCap
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.SplitRange
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2)) (a : A)

theorem beta (hu : X.discountedUpper P a ≤ I.q) :
    X.discountedLoad P a < I.c * I.q + X.upperWindow a := by
  apply (X.discountedLoad_lt_discountedUpper P a).trans_le
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) I.e2_pos.le) _

theorem compatible (hu : X.discountedUpper P a ≤ I.q) :
    X.discountedLower P a ≤ I.q := by
  have hc : 0 < I.c := I.e2_pos
  have hr : I.rho2 < I.c := I.rho2_lt_e3.trans_le I.e3_le_e2
  have hq : 0 ≤ (I.q : ℝ) := by exact_mod_cast (show 0 ≤ I.q by linarith [I.one_le_q])
  rw [K3FractionalFlow.discountedLower,Int.ceil_le,div_le_iff₀ hc,max_le_iff]
  exact ⟨mul_nonneg hq hc.le,by
    linarith [beta X P a hu,(X.windows.upper_bounds a).2.1,(X.windows.lower_bounds a).2.1]⟩

omit [Fintype V] in
theorem path_count {k : ℤ} (W : SingleCapWitness X P a k) :
    (P.arcCount (inCut tail head W.set) : ℝ) =
      (P.flow a : ℝ) + (if I.terminal 2 ∈ W.set then 1 else 0) -
        (if I.source ∈ W.set then 1 else 0) := by
  have h := P.crossing_count W.set
  rw [W.unique_exit] at h
  simp only [DirectedPath.arcCount,Finset.sum_singleton] at h ⊢
  split_ifs at * <;> exact_mod_cast (by omega : _)

theorem necessary (hu : X.discountedUpper P a ≤ I.q) (W : SingleCapWitness X P a I.q) :
    I.c < I.e3 * ((P.flow a : ℝ) + (if I.terminal 2 ∈ W.set then 1 else 0) -
        (if I.source ∈ W.set then 1 else 0)) +
      I.rho2 * (1 + (if I.terminal 1 ∈ W.set then 1 else 0) -
        (if I.source ∈ W.set then 1 else 0)) := by
  have h := (masterSingleCapInequality X (X.pathDecomposition _ _) P a I.q W).1
  rw [path_count X P a W] at h
  push_cast at h
  linarith [beta X P a hu,(X.windows.upper_bounds a).2.1]

/-- A supplied witness never contains the source if the path avoids
the capped arc, even at m=1. This does not extract a witness at m=1. -/
theorem avoided (hu : X.discountedUpper P a ≤ I.q) (W : SingleCapWitness X P a I.q)
    (hj : P.flow a = 0) : I.source ∉ W.set := by
  intro hs
  have h := necessary X P a hu W
  rw [hj,if_pos hs,Int.cast_zero] at h
  split_ifs at h <;> linarith [I.rho2_lt_e3,(show I.e3 ≤ I.c from I.e3_le_e2),I.rho2_nonneg,(show 0 < I.e3 from I.d3_pos)]

/-- Recover the historical local source-inside thin-cap fragment. -/
theorem thin_source (ht : X.Thin a) (W : SingleCapWitness X P a (1 + P.flow a)) :
    I.source ∉ W.set := by
  intro hs
  have h := (masterSingleCapInequality X (X.pathDecomposition _ _) P a _ W).1
  rw [path_count X P a W,if_pos hs,K3FractionalFlow.discountedLoad] at h
  push_cast at h
  have h₁ : (P.flow a : ℝ) * I.c ≥ 0 :=
    mul_nonneg (by exact_mod_cast P.flow_nonneg a) I.e2_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (X.windows.normalized_bounds 1 a).2 I.rho2_nonneg
  change X.aggregate a < I.e3 at ht
  split_ifs at h <;>
    linarith [I.rho2_lt_e3,(show I.e3 ≤ I.c from I.e3_le_e2),I.rho2_nonneg,(X.windows.load_difference_bounds a).1]

theorem feasible (hm : 2 ≤ I.m) (hu : X.discountedUpper P a ≤ I.q)
    (hgap : I.e3 * ((P.flow a : ℝ) + 1) + 2 * I.rho2 ≤ I.c) :
    SingleCapFeasible X P a I.q := by
  by_contra h
  obtain ⟨W⟩ := exists_singleCapWitness_of_infeasible X (X.pathDecomposition _ _)
    hm P a I.q (compatible X P a hu) h
  have hh := necessary X P a hu W
  have hs := splitCap_witness_source_not_mem_m_ge_two X (X.pathDecomposition _ _) hm P a hu W
  rw [if_neg hs] at hh
  have he : 0 < I.e3 := I.d3_pos
  split_ifs at hh <;> linarith [I.rho2_nonneg]

theorem large_m (hm : 4 ≤ I.m) (hu : X.discountedUpper P a ≤ I.q) :
    SingleCapFeasible X P a I.q := by
  apply feasible X P a (by omega) hu
  have he : 0 < I.e3 := I.d3_pos
  have h₁ : (P.flow a : ℝ) ≤ 1 := by exact_mod_cast P.flow_le_one a
  have h₂ : (4 : ℝ) ≤ I.m := by exact_mod_cast hm
  have hc : I.c = I.m * I.e3 := rfl
  linarith [mul_le_mul_of_nonneg_left h₁ he.le,mul_le_mul_of_nonneg_right h₂ he.le,I.rho2_lt_e3]

end Msverify.K3.SplitRange
