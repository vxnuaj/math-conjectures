import Covering.Facet

/-! A finite relative-error theorem and its exact density formulation. -/
open Real
noncomputable section
namespace Cube

def start (r q : ℕ) := scale r q*(scale r q^13 + cutDim r q)
def quotient (q n d l t : ℕ) := density q n d l t / frac q d l t

variable {n d l t r q : ℕ} [NeZero q]

lemma vertex_lift (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hu : t ≤ number q d l) (hm : cutDim r q ≤ d-l)
    (ht : d.choose l*(scale r q^9*(d-l)^2) ≤ t) :
    affordable (Fin n) q d l t ((1+11*err r)*frac q d l t) := by
  have hc : (0:ℝ) < d.choose l := Nat.cast_pos.mpr (Nat.choose_pos hl.le)
  have he : ((scale r q^9*(d-l)^2:ℕ):ℝ) ≤ frac q d l t*(q:ℝ)^(d-l) := by
    apply le_of_mul_le_mul_right _ hc
    rw [frac_split' hl.le,mul_comm]
    exact_mod_cast ht
  obtain ⟨s,hs,hv⟩ := vertex_target hr hq ⟨frac_nn,frac_le hl.le hu⟩
    (by omega : 0 < d-l) (by omega : d-l ≤ n-l) hm he
  apply (affordable.stars_lift (n := n) (l := l) (d := d) hv).mono _ le_rfl
  have hb := mul_le_mul_of_nonneg_right hs hc.le
  rw [frac_split' hl.le,mul_comm (s:ℝ)] at hb
  exact_mod_cast hb

theorem finite_sharp (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : start r q ≤ d) (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l) :
    affordable (Fin n) q d l t ((1+11*err r)*frac q d l t) := by
  have hB := scale_pos hr hq
  have he := err_pos hr
  have hc : 0 ≤ frac q d l t := frac_nn
  unfold start at hd
  by_cases hm : scale r q*(d-l) < d
  · by_cases ha : d.choose l < 4*r*t
    · have hd' : scale r q^13 ≤ d := le_trans
        ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hB)) hd
      apply (Palette.near hr hq hl hd' hm ht hu ha).mono le_rfl
      exact mul_le_mul_of_nonneg_right (by linarith) hc
    exact (zero_anchor hr hq hl ht hu (le_of_not_gt ha)).mono le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) hc)
  have h := Nat.le_of_mul_le_mul_left (hd.trans (le_of_not_gt hm)) hB
  by_cases hs : d.choose l*(scale r q^9*(d-l)^2) ≤ t
  · exact vertex_lift hr hq hl hn hu (by omega) hs
  have h' : t ≤ d.choose l * (scale r q^11*(d-l)^2) :=
    (le_of_not_ge hs).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right hB (by decide))))
  exact (three hr hq hl ht hu (by omega) (le_of_not_gt hm) h').mono le_rfl
    (mul_le_mul_of_nonneg_right (by linarith) hc)

lemma frac_pos (hl : l ≤ d) (ht : 0 < t) : 0 < frac q d l t :=
  div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr (number_pos hl))

theorem ratio_finite (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : l < d) (hn : d ≤ n)
    (hd : start r q ≤ d) (ht : scale r q^9*d^2 ≤ t) (hu : t ≤ number q d l) :
    1 ≤ quotient q n d l t ∧ quotient q n d l t ≤ 1+11*err r := by
  have hB := scale_pos hr hq
  have ht' : 0 < t := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hB)
    (Nat.pow_pos (show 0 < d by omega))) ht
  have hp := frac_pos (q := q) hl.le ht'
  rw [quotient,le_div_iff₀ hp,one_mul,div_le_iff₀ hp]
  exact ⟨density_ge hn hl.le hu,(density_bound hn hl.le hu).mpr (finite_sharp hr hq hl hn hd ht hu)⟩

end Cube
