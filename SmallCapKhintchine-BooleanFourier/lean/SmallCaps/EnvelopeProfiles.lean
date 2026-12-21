import SmallCaps.Specification
import SmallCaps.MajorMean

/-! The Gaussian expressions in the main proof, the exact width
window of the text, and the finite walk polynomial checks. -/

noncomputable section
namespace SmallCaps
open Real MeasureTheory Set
variable {m k : ℕ} {b t r ε δ Λ : ℝ}

theorem gaussian_last (w : ℝ) :
    gaussian (fun z => z*sg (w+z)) = 2*φ w := by
  have he : (fun z : ℝ => z*sg (w+z)*φ z) =ᵐ[volume]
      fun z => 2*(Ioi (-w)).indicator (fun x => x*φ x) z - z*φ z := by
    have h : ∀ᵐ z : ℝ, z ≠ -w := by rw [ae_iff]; simp
    filter_upwards [h] with z hz
    rcases lt_or_gt_of_ne hz with hh|hh
    · rw [indicator_of_notMem (mt mem_Ioi.mp hh.not_gt),sg,if_neg (by linarith)]
      ring
    rw [indicator_of_mem (mem_Ioi.mpr hh),sg,if_pos (by linarith)]
    ring
  rw [gaussian,integral_congr_ae he,integral_sub
    ((φ_first.indicator measurableSet_Ioi).const_mul _) φ_first,integral_const_mul,
    integral_indicator measurableSet_Ioi,φ_first_tail,φ_centered]
  simp [φ]

theorem gaussian_residual (m : ℕ) (t : ℝ) :
    E (fun x : Cube m => gaussian (fun z => z*sg (t*walk x+z))) = R m t := by
  simp only [gaussian_last,E_mul,R]

theorem excess_as_call (ho : Odd m) (hb : 0 ≤ b) (hr : 0 < r) :
    2 * E (fun x : Cube m => gaussian (fun z => max (r*z-b*|walk x|) 0)) =
      excess m b r := by
  have he (w : ℝ) : 2 * gaussian (fun z => max (r*z-b*|w|) 0) =
      r*(2*φ (b/r*w))-b*(|w|-|w| *response (b/r*|w|)) := by
    have he' : (fun z => max (r*z-b*|w|) 0) = fun z => r * max (z-(b/r*|w|)) 0 := by
      ext z
      rw [mul_max_of_nonneg _ _ hr.le,mul_sub,mul_zero,← mul_assoc,mul_div_cancel₀ _ hr.ne']
    have hh : φ (b/r*|w|) = φ (b/r*w) := by simp [φ,mul_pow]
    rw [he',show gaussian (fun z => r*max (z-b/r*|w|) 0) =
      r*gaussian (fun z => max (z-b/r*|w|) 0) by
        simp only [gaussian,mul_assoc,integral_const_mul],
      normal_call (show 0 ≤ b/r*|w| by positivity),hh]
    field_simp
  rw [← E_mul]
  simp only [he,E_sub,E_mul,walk_mean ho,excess,R,corr]

theorem mix_as_excess (m : ℕ) (hb : 0 ≤ b) (hr : 0 < r) :
    E (fun x : Cube m => gaussian (fun z => |b*walk x+r*z|)) =
      b*(m*u m) + excess m b r := by
  simp only [normal_mix hb hr,E_add,E_mul,corr,R,excess]
  ring

/-- The sufficient range with 13 Q(C), C = max Λ 4. -/
theorem envelope_window (peak : CapPeak δ) (stop : Stop Λ) (hl : 1 ≤ Λ)
    (ho : Odd m) (p : ℕ) (he : 0 < ε)
    (hd : ε ≤ δ) (hs : ε ≤ 1/1000) (hw : ε ≤ 1/(48*(max Λ large)^2))
    (ht : ε ≤ 13*((1-response (max Λ large))/2))
    (hb : 2+2*(p:ℝ) ≤ ε*m) : WidthData m (m+2+2*p) ε Λ := by
  have h := band_of_span ho he hs p (by push_cast; linarith only [hb])
  have hC : 0 < max Λ large := lt_max_of_lt_right large_pos
  refine ⟨h,⟨hl,?_,by linarith only [ht]⟩,stop,h.cap_localize peak hd⟩
  rw [le_div_iff₀ (by positivity)] at hw
  linarith only [hw]

theorem walk_polynomials {x : ℝ} (hx : 0 < x) :
    lowWalk (x+2)^2-(1-1/(x+1)^2)*lowWalk x^2 =
        (4*x^2+5*x-8)/(16*x*(x+1)^2*(x+2)^2) ∧
    highWalk (x+2)^2-(1-1/(x+1)^2)*highWalk x^2 =
        -(64*x^6+576*x^5+2016*x^4+3287*x^3+2256*x^2+336*x+32)/
        (256*x^3*(x+1)^2*(x+2)^4) := by
  unfold lowWalk highWalk
  constructor <;> field_simp <;> ring

end SmallCaps
