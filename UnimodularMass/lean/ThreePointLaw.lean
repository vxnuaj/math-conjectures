import SignedLocal
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples

structure Three where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 < b
  hc : 0 ≤ c
  norm : a + b + c = 1
  lc : a*c ≤ b^2

namespace Three
variable (T : Three)

def atom (k : ℤ) := if k = 0 then T.a else if k = 1 then T.b else if k = 2 then T.c else 0

theorem off (k : ℤ) (h : k < 0 ∨ 2 < k) : T.atom k = 0 := by
  simp [atom,show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega]

theorem inside (k : ℤ) (h : T.atom k ≠ 0) : 0 ≤ k ∧ k ≤ 2 := by
  by_contra v
  exact h (T.off _ (by omega))

theorem series (g : ℤ → ℝ) :
    HasSum (fun k => g k * T.atom k)
      (g 0 * T.a + g 1 * T.b + g 2 * T.c) := by
  have e : (∑ k ∈ ({0,1,2} : Finset ℤ), g k * T.atom k) =
      g 0 * T.a + g 1 * T.b + g 2 * T.c := by
    norm_num [atom]
    ring
  rw [← e]
  apply hasSum_sum_of_ne_finset_zero
  intro k h
  simp at h
  rw [T.off k (by omega),mul_zero]

def law : Law where
  p := T.atom
  nonneg k := by unfold atom; split_ifs <;> first | exact T.ha | exact T.hb.le | exact T.hc | exact le_rfl
  prob := by simpa only [one_mul,T.norm] using T.series (fun _ => 1)
  interval i j k ij jk e f := by
    rcases ij.eq_or_lt with rfl|a
    · exact e
    rcases jk.eq_or_lt with rfl|b
    · exact f
    have u := T.inside i e.ne'
    have v := T.inside k f.ne'
    rw [show j = 1 by omega]
    simpa [atom] using T.hb
  lc k := by
    by_cases h : k = 1
    · subst k
      norm_num [atom]
      exact T.lc
    rcases (show k-1 < 0 ∨ 2 < k+1 by omega) with e|e
    · rw [T.off _ (Or.inl e),zero_mul]
      exact sq_nonneg _
    rw [T.off _ (Or.inr e),mul_zero]
    exact sq_nonneg _
  second := (T.series (fun k => (k:ℝ)^2)).summable

theorem mean : T.law.mean = T.b+2*T.c := by
  simpa only [law,Law.mean,Int.cast_zero,Int.cast_one,Int.cast_ofNat,one_mul,zero_mul,zero_add]
    using (T.series (fun k => (k:ℝ))).tsum_eq

theorem variance : T.law.variance = T.b+4*T.c-(T.b+2*T.c)^2 := by
  rw [Law.variance,T.mean]
  have e := (T.series (fun k => ((k:ℝ) - (T.b + 2*T.c))^2)).tsum_eq
  change (∑' k : ℤ, ((k:ℝ) - (T.b + 2*T.c)) ^ 2 * T.atom k) = _
  rw [e]
  push_cast
  linear_combination (T.b + 2*T.c)^2 * T.norm

def bit {t : ℝ} (lo : 0 < t) (hi : t ≤ 1) : Three :=
  ⟨1-t,t,0,by linarith,lo,le_rfl,by ring,by rw [mul_zero]; exact sq_nonneg _⟩

def rare {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/3) : Three :=
  ⟨t,1-2*t,t,lo,by linarith,lo,by ring,by rw [sq]; exact mul_self_le_mul_self lo (by linarith)⟩

end Three
end Mass.Examples
