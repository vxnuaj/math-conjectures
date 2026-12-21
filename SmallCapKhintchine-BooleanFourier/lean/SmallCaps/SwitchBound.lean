import SmallCaps.SwitchPremium

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

theorem above_zero {f g : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, 0 ≤ y → 0 ≤ g y)
    (hx : 0 ≤ x) : f 0 ≤ f x := by
  have h : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
      (fun z _ => (hd z).hasDerivWithinAt)
    exact fun z hz => hg z (interior_subset hz)
  exact h Set.self_mem_Ici hx hx

theorem premium_mid (x : ℝ) (hh : 0 ≤ h) :
    2*premium x ≤ premium (x-h)+premium (x+h) := by
  let f := fun z => premium (x-z)+premium (x+z)
  have hd (z : ℝ) : HasDerivAt f (response (x+z)-response (x-z)) z := by
    have d := hasDerivAt_id' z
    have he := ((premium_deriv (x-z)).comp z (d.const_sub x)).fun_add
      ((premium_deriv (x+z)).comp z (d.const_add x))
    convert he using 1 <;> try rfl
    ring
  simpa [f,two_mul] using above_zero hd (fun z hz =>
    sub_nonneg.mpr (response_increasing.monotone (by linarith))) hh

theorem premium_step (x : ℝ) (hh : 0 ≤ h) :
    4*h*premium x ≤ second (x-h)-second (x+h) := by
  let f := fun z => second (x-z)-second (x+z)-4*z*premium x
  have hd (z : ℝ) : HasDerivAt f
      (2*(premium (x-z)+premium (x+z)-2*premium x)) z := by
    have d := hasDerivAt_id' z
    have he := (((second_deriv (x-z)).comp z (d.const_sub x)).fun_sub
      ((second_deriv (x+z)).comp z (d.const_add x))).fun_sub
        ((d.const_mul 4).mul_const (premium x))
    convert he using 1 <;> try rfl
    ring
  have he := above_zero hd (fun z hz => mul_nonneg (by norm_num)
    (sub_nonneg.mpr (premium_mid _ hz))) hh
  simpa [f,sub_nonneg] using he

theorem premium_sum (ht : 0 < t) (l : ℕ) :
    4*t*(∑ j ∈ range l, premium (t*point j)) < 1 := by
  let p := fun j : ℕ => second (2*t*j)
  have he (j : ℕ) : 4*t*premium (t*point j) ≤ -(p (j+1)-p j) := by
    rw [neg_sub]
    unfold p
    have h := premium_step (t*point j) ht.le
    rwa [show t*point j - t = 2*t*j by unfold point; ring,
      show t*point j + t = 2*t*↑(j+1:ℕ) by unfold point; push_cast; ring] at h
  rw [mul_sum]
  apply lt_of_le_of_lt (sum_le_sum fun j _ => he j)
  rw [sum_neg_distrib,sum_range_sub]
  unfold p
  rw [Nat.cast_zero,mul_zero,show second 0 = 1 by simp [second,response]]
  exact by linarith only [second_pos (2*t*l)]

def gain (m : ℕ) (t : ℝ) := R m t - t*(m*u m - corr m t)

theorem gain_sum (ho : Odd m) (t : ℝ) :
    gain m t = E (fun x : Cube m => premium (t*|walk x|)) := by
  have he (w : ℝ) : premium (t*|w|) =
      2*φ (t*w) - t*(|w|-|w| * response (t*|w|)) := by
    have h : φ (t*|w|) = φ (t*w) := by simp [φ,mul_pow]
    rw [premium,h]; ring
  simp only [he,E_sub,E_mul,walk_mean ho]
  rfl

theorem gain_pos (ho : Odd m) (ht : 0 ≤ t) : 0 < gain m t := by
  rw [gain_sum ho,E]
  exact div_pos (sum_pos (fun _ _ => premium_pos (by positivity)) univ_nonempty) (by positivity)

/-- A uniform quadratic tangent estimate valid at every noise ratio. -/
theorem gain_bound (ho : Odd m) (ht : 0 < t) : 2*t*gain m t < u (m+2) := by
  obtain ⟨l,rfl⟩ := ho
  rw [gain_sum (show Odd (2*l+1) from ⟨_,rfl⟩),abs_walk l (fun x => premium (t*x)),
    ← weight_center l,pow_succ]
  have hh := sum_le_sum (s := range (l+1)) fun j _ => mul_le_mul_of_nonneg_right (weight_max l j)
    (premium_pos (mul_pos ht (point_pos j)).le).le
  rw [← mul_sum] at hh
  have hp := mul_lt_mul_of_pos_left (premium_sum ht (l+1)) (weight_pos (Nat.zero_le l))
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,hp]

end SmallCaps.Switch

