import SmallCaps.TailIntegral

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def rat (a : Vec n) (t : ℝ) := upperTail a t / gaussTail t
def aligned (a : Vec n) (t h : ℝ) := ∀ x, numerator ((lin a x-t)/(2*h)) = 0
def initial (t : ℝ) := 1000 ≤ t ∧ budget ≤ t
def spacing (t h : ℝ) := t^3*h

theorem mills_low (ht : 1000 ≤ t) : 9/10 ≤ mills t := by
  have ht' : 0 < t := by linarith only [ht]
  apply le_trans _ (mills_bounds ht').1
  field_simp
  nlinarith only [ht]

theorem mass_one : 1 ≤ mass0 := by
  apply le_of_sq_le_sq _ mass0_pos.le
  rw [mass0_sq]
  linarith only [pi_gt_three]

theorem mass_ratio (ht : 0 < t) (a : Vec n) :
    mass0 * (rat a t * mills t) = scaleTail t * upperTail a t := by
  have hm := mass0_pos
  have he := tail_pos t
  rw [rat,mills,← mod_tail ht]
  field_simp

theorem spectral_bound (H : Band a t h) :
    exp (deficit a t)*rat a t * mills t ≤
      mills t + adj t h + shift a t + budget * remainder a t ∧
    (aligned a t h → mills t + adj t h + shift a t - budget * remainder a t ≤
      exp (deficit a t)*rat a t * mills t) := by
  have hl := spectral_tail H.unit H.tpos H.pos
  have hm : exp (deficit a t)*(scaleTail t * upperTail a t) =
      mass0*(exp (deficit a t)*rat a t * mills t) := by
    rw [← mass_ratio H.tpos]
    ring
  have hw := mul_le_mul_of_nonneg_left hl.1 (exp_pos (deficit a t)).le
  change exp (deficit a t)*(scaleTail t*upperTail a t) ≤ _ at hw
  rw [hm,← mul_assoc (exp _) (exp _),← exp_add,add_neg_cancel,exp_zero,one_mul] at hw
  have hd := mul_nonneg budget_nn (rem_pos H).le
  obtain ⟨h₁,h₂⟩ := abs_le.mp (band_integral H)
  constructor
  · apply le_of_mul_le_mul_left _ mass0_pos
    linarith only [h₂,hw,mul_le_mul_of_nonneg_right mass_one hd]
  intro ha
  have he : scaleTail t * upperTail a t = exp (-deficit a t)*bandIntegral a t h := hl.2 ha
  rw [he,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hm
  apply le_of_mul_le_mul_left _ mass0_pos
  linarith only [hm,h₁,mul_le_mul_of_nonneg_right mass_one hd]

theorem shift_le (a : Vec n) (ht : 0 < t) : shift a t ≤ 2 * deficit a t / t^2 := by
  unfold shift curvature
  field_simp
  linarith only [drift_lower a t,deficit_bound a t,sq_nonneg (drift a t)]

theorem small_budget (H : Band a t h) (hb : budget ≤ t) :
    budget * remainder a t ≤ deficit a t / t^2 := by
  apply (mul_le_mul_of_nonneg_right hb (rem_pos H).le).trans_eq
  have ht := H.tpos
  unfold remainder
  field_simp

theorem spacing_bound (H : Band a t h) (hb : budget ≤ t) (hc : gaussTail t ≤ upperTail a t) :
    spacing t h ≤ 52 := by
  have ht := H.tpos
  have hh := H.pos
  have hd := H.dpos
  have hl : 1 ≤ rat a t := (one_le_div (tail_pos t)).mpr hc
  have hm : (1+deficit a t)*mills t ≤ mills t+adj t h+shift a t+budget*remainder a t := by
    apply le_trans _ (spectral_bound H).1
    apply mul_le_mul_of_nonneg_right _ (by linarith only [mills_low H.large])
    exact (show 1+deficit a t ≤ exp (deficit a t) by linarith only [add_one_le_exp (deficit a t)]).trans
      (le_mul_of_one_le_right (exp_pos _).le hl)
  have hs : 3*deficit a t/t^2 ≤ deficit a t/10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show 30 ≤ t^2 by nlinarith only [H.large]) hd.le]
  have hu : adj t h ≤ 2*t*h := by
    unfold adj
    linarith only [mul_le_mul_of_nonneg_left H.th (mul_pos ht hh).le,mul_pos ht hh]
  have hc' : deficit a t ≤ 4*t*h := by
    have he : shift a t+budget*remainder a t ≤ 3*deficit a t/t^2 := by
      have hf := add_le_add (shift_le a ht) (small_budget H hb)
      exact hf.trans_eq (by ring)
    linarith only [hm,he,hs,hu,mul_le_mul_of_nonneg_left (mills_low H.large) hd.le,hd]
  apply le_of_mul_le_mul_right _ (mul_pos ht hh)
  unfold spacing
  linarith only [H.size,hc']

end SmallCaps.GV

