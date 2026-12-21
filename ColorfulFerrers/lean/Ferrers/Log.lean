import Ferrers.Spectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Finset Matrix
noncomputable section
namespace Ferrers

def phi (x : ℝ) := -Real.log (1-x) - x^2/2
def slope (x : ℝ) := 1/(1-x) - x

theorem slope_mono {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (le : a ≤ b) : slope a ≤ slope b := by
  have pa := sub_pos.mpr (le.trans_lt hb)
  have pb := sub_pos.mpr hb
  have h := mul_le_one₀ (sub_le_self 1 ha) pb.le (sub_le_self 1 (ha.trans le))
  unfold slope
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr h)]

theorem phi_slope {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) (lt : a < b) :
    slope a * (b-a) ≤ phi b - phi a ∧ phi b - phi a ≤ slope b * (b-a) := by
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt phi (slope x) x := by
    have l := (hasDerivAt_id' x).const_sub 1
    have r := ((hasDerivAt_id' x).pow 2).div_const 2
    convert ((l.log (sub_pos.mpr hx).ne').neg.sub r) using 1 <;> try rfl
    unfold slope
    ring
  obtain ⟨c,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope phi slope lt
    (fun z hz => (hd z (hz.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hz.2.trans hb))
  have d := sub_pos.mpr lt
  rw [← le_div_iff₀ d,← div_le_iff₀ d,← e]
  exact ⟨slope_mono ha (r.trans hb) l.le,slope_mono (ha.trans l.le) hb r.le⟩

theorem phi_tangent {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1) :
    slope a * (b-a) ≤ phi b - phi a := by
  rcases lt_trichotomy a b with l|e|r
  · exact (phi_slope ha hb' l).1
  · simp [e]
  · linarith only [(phi_slope hb ha' r).2]

variable {m : ℕ}
theorem log_sum (b z : Fin m → ℝ) (ord : Antitone b)
    (hb : ∀ i, 0 ≤ b i ∧ b i < 1) (hz : ∀ i, 0 ≤ z i ∧ z i < 1)
    (a : Fin m → Fin m → ℝ) (nn : ∀ i j, 0 ≤ a i j)
    (rows : ∀ i, ∑ j, a i j = 1) (cols : ∀ j, ∑ i, a i j = 1)
    (dom : Dominates (fun i => ∑ j, a i j * z j) b) :
    ∑ i, phi (b i) ≤ ∑ i, phi (z i) := by
  have d := dom (fun i => slope (b i))
    (fun i j h => slope_mono (hb j).1 (hb i).2 (ord h))
    (fun i => (show 0 ≤ slope 0 by norm_num [slope]).trans
      (slope_mono le_rfl (hb i).2 (hb i).1))
  have h (i) : slope (b i) * (∑ j, a i j * z j - b i) ≤ ∑ j, a i j * phi (z j) - phi (b i) := by
    have ineq := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
      (phi_tangent (hb i).1 (hb i).2 (hz j).1 (hz j).2) (nn i j)
    simp only [mul_left_comm (a i _) (slope (b i)),mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
      rows,one_mul] at ineq
    rw [mul_sub]
    exact ineq
  have res := d.trans (sum_le_sum fun i _ => h i)
  rw [sum_sub_distrib,sum_comm] at res
  simpa only [← sum_mul,cols,one_mul] using sub_nonneg.mp res
end Ferrers
