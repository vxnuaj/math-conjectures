/- Necessary total thin exit mass for forcing an ordinary carrier. -/
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.ThinLoss

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

theorem balance (S : Finset V) :
    (∑ v ∈ S, div tail head (Caps.z X) v) * I.c =
      I.c * (∑ v ∈ S, lowerSupply tail head I v : ℤ) +
      I.rho2 * ((if I.source ∈ S then 1 else 0) - if I.terminal 1 ∈ S then 1 else 0) +
      I.d3 * ((if I.source ∈ S then 1 else 0) - if I.terminal 2 ∈ S then 1 else 0) := by
  rw [Caps.cut_eq,X.aggregate_cut_eq_lower_residuals]
  ring

theorem necessary (S : Finset V) (h :
    1 ≤ (∑ v ∈ S, lowerSupply tail head I v) +
      ∑ a ∈ inCut tail head S, X.undiscountedLower a) :
    I.c ≤ (∑ a ∈ outCut tail head S, X.aggregate a) +
      I.rho2 * ((if I.terminal 1 ∈ S then 1 else 0) - if I.source ∈ S then 1 else 0) +
      I.d3 * ((if I.terminal 2 ∈ S then 1 else 0) - if I.source ∈ S then 1 else 0) := by
  have hc : 0 < I.c := I.e2_pos
  have H := balance X S
  rw [crossing_identity,sub_mul] at H
  have hi : ∑ a ∈ inCut tail head S, (X.undiscountedLower a : ℝ) ≤
      ∑ a ∈ inCut tail head S, Caps.z X a :=
    Finset.sum_le_sum fun a _ => Int.le_floor.mp (Caps.rows X a).2.1
  have ho : (∑ a ∈ outCut tail head S, Caps.z X a) * I.c ≤
      ∑ a ∈ outCut tail head S, X.aggregate a := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    rw [Caps.z,div_mul_cancel₀ _ hc.ne']
    exact sub_le_self _ (mul_nonneg I.rho1_nonneg (X.normalized_nonneg _ _))
  have h' : (1:ℝ) ≤ (∑ v ∈ S, (lowerSupply tail head I v : ℝ)) +
      ∑ a ∈ inCut tail head S, (X.undiscountedLower a : ℝ) := by exact_mod_cast h
  push_cast at H
  linarith [mul_le_mul_of_nonneg_right hi hc.le,mul_le_mul_of_nonneg_right h' hc.le]

theorem unique (S : Finset V) (a : A) (he : outCut tail head S = {a}) (ht : X.Thin a)
    (h : 1 ≤ (∑ v ∈ S, lowerSupply tail head I v) +
      ∑ e ∈ inCut tail head S, X.undiscountedLower e) :
    I.source ∉ S ∧ I.m ≤ 2 ∧ (2 ≤ I.m → I.terminal 1 ∈ S ∧ I.terminal 2 ∈ S) := by
  have H := necessary X S h
  rw [he,Finset.sum_singleton] at H
  have h1 : I.d3 ≤ I.c := I.e3_le_e2
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  have hd : I.c = (I.m : ℝ) * I.d3 := rfl
  change X.aggregate a < I.d3 at ht
  have h2 : I.m ≤ 2 := by
    by_contra! h3
    have hm : (3:ℝ) ≤ I.m := by exact_mod_cast (show 3 ≤ I.m by omega)
    have hn := mul_le_mul_of_nonneg_right hm I.d3_pos.le
    split_ifs at H <;> linarith [I.rho2_nonneg,I.d3_pos]
  refine ⟨?_,h2,?_⟩
  · intro hs
    rw [if_pos hs] at H
    split_ifs at H <;> linarith [I.rho2_nonneg,I.d3_pos]
  · intro hm
    have hn : 2 * I.d3 ≤ I.c := two_e3_le_c_of_two_le_m hm
    split_ifs at H <;> first | solve | constructor <;> assumption | linarith [I.rho2_nonneg,I.d3_pos]

theorem discounted_unique (S : Finset V) (a : A) (he : outCut tail head S = {a}) (ht : X.Thin a)
    (P : DirectedPath tail head I.source (I.terminal 2))
    (h : 1 ≤ (∑ v ∈ S, lowerSupply tail head I v) +
      ∑ e ∈ inCut tail head S, X.discountedLower P e) :
    I.source ∉ S ∧ I.m ≤ 2 ∧ (2 ≤ I.m → I.terminal 1 ∈ S ∧ I.terminal 2 ∈ S) :=
  unique X S a he ht (h.trans (add_le_add (le_refl _)
    (Finset.sum_le_sum fun e _ => X.discountedLower_le_undiscountedLower P e)))

end Msverify.K3.ThinLoss
