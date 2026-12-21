import EvenKhintchine.Cube

noncomputable section
namespace EK
open Real Filter Topology

variable {p x : ℝ}

def gradPower (p x : ℝ) : ℝ := x * |x|^(p-2)

theorem abs_power_sq (x p : ℝ) : |x|^p = (x^2)^(p/2) := by
  rw [← sq_abs,← rpow_natCast_mul (abs_nonneg _)]
  push_cast;ring_nf

theorem abs_power_mul (x : ℝ) (hp : 2 < p) : |x|^p = x * gradPower p x := by
  unfold gradPower
  rw [← mul_assoc,← sq,← sq_abs,← rpow_two,← rpow_add_of_nonneg (abs_nonneg _)
    (by norm_num) (by linarith),show 2+(p-2)=p by ring]

theorem abs_power_deriv (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y|^p) (p * gradPower p x) x := by
  simp_rw [abs_power_sq]
  have h := ((hasDerivAt_id' x).fun_pow 2).rpow_const (p:=p/2) (Or.inr (by linarith))
  convert! h using 1
  simp only [gradPower,show p/2-1=(p-2)/2 by ring,← abs_power_sq,Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  ring

theorem gradPower_pos_formula (hp : 2 < p) (hx : 0 ≤ x) :
    gradPower p x = x^(p-1) := by
  rw [gradPower,abs_of_nonneg hx,show p-1=1+(p-2) by ring,rpow_add_of_nonneg hx
    (by norm_num) (by linarith),rpow_one]

theorem gradPower_neg (p x : ℝ) : gradPower p (-x) = -gradPower p x := by
  rw [gradPower,gradPower,abs_neg,neg_mul]

theorem gradPower_deriv (hp : 2 < p) (x : ℝ) :
    HasDerivAt (gradPower p) ((p-1)*|x|^(p-2)) x := by
  have he : p-1-1 = p-2 := by ring
  rcases lt_trichotomy 0 x with hx|rfl|hx
  · have h := hasDerivAt_rpow_const (x:=x) (p:=p-1) (Or.inl hx.ne')
    rw [he] at h
    rw [abs_of_pos hx]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact gradPower_pos_formula hp (le_of_lt hy)
  · rw [abs_zero,zero_rpow (sub_pos.mpr hp).ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have h : Continuous (fun t : ℝ => |t|^(p-2)) := by
      fun_prop (disch := first | linarith | right;linarith)
    have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
    rw [abs_zero,zero_rpow (sub_pos.mpr hp).ne'] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 0 := hy
    simp [gradPower,hy']
  · have h := (((hasDerivAt_id' x).neg).rpow_const (p:=p-1) (Or.inr (by linarith))).neg
    simp only [Pi.neg_apply,neg_mul,one_mul,neg_neg,he] at h
    rw [abs_of_neg hx]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    have hy' : y < 0 := hy
    rw [← neg_neg (gradPower p y),← gradPower_neg,gradPower_pos_formula hp (by linarith)]
    rfl

end EK
