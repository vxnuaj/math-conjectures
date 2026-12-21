import SmallCaps.GridDir

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

/-! An absolute-moment identity, with its normalization left as a
strictly positive integral since it will cancel. -/
def kernel (v u : ℝ) := (1-cos (v*u))/u^2
def mass := ∫ u, kernel 1 u

theorem bump_int : Integrable QI.bump := by
  by_contra h
  have he : (∫ t, QI.bump t) = π := by simpa only [QI.bump,one_div] using Tilt.cauchy_integral
  rw [integral_undef h] at he
  exact pi_pos.ne he

theorem kernel_nn (v u : ℝ) : 0 ≤ kernel v u :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

theorem kernel_bound (v u : ℝ) : |kernel v u| ≤ (2+v^2)*QI.bump u := by
  rw [abs_of_nonneg (kernel_nn _ _),kernel,QI.bump,mul_one_div]
  by_cases hu : u=0
  · simp only [hu,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero]
    positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := one_sub_sq_div_two_le_cos (x := v*u)
  linarith only [h1,mul_le_mul_of_nonneg_right (neg_one_le_cos (v*u)) (sq_nonneg u),
    mul_nonneg (sq_nonneg v) (sq_nonneg u)]

theorem kernel_int (v : ℝ) : Integrable (kernel v) := by
  apply Integrable.mono' (bump_int.const_mul (2+v^2))
    (by unfold kernel; exact Measurable.aestronglyMeasurable (by fun_prop))
  exact Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact kernel_bound v u

theorem mass_pos : 0 < mass := by
  apply (integral_pos_iff_support_of_nonneg (kernel_nn 1) (kernel_int 1)).mpr
  have hu : 0 < volume (Set.Ioo (0:ℝ) π) := isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr pi_pos)
  apply hu.trans_le
  apply measure_mono
  intro t ht
  have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) ht.2.le ht.1
  rw [cos_zero] at hc
  rw [Function.mem_support,kernel,one_mul]
  exact (div_pos (sub_pos.mpr hc) (pow_pos ht.1 _)).ne'

theorem kernel_eq (v : ℝ) : (∫ u, kernel v u) = mass*|v| := by
  by_cases hv : v=0
  · simp [hv,kernel]
  have he (u : ℝ) : kernel v u = v^2*kernel 1 (v*u) := by
    rw [kernel,kernel,one_mul,mul_pow,← div_div]
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (kernel 1),smul_eq_mul,
    abs_inv,← sq_abs v,← mass]
  field_simp

theorem E_integrable (G : Cube n → ℝ → ℝ) (hg : ∀ x, Integrable (G x)) :
    Integrable (fun u => E (fun x => G x u)) :=
  (integrable_finsetSum univ (fun x _ => hg x)).div_const _

theorem integral_E (G : Cube n → ℝ → ℝ) (hg : ∀ x, Integrable (G x)) :
    (∫ u, E (fun x => G x u)) = E (fun x => ∫ u, G x u) := by
  unfold E
  rw [integral_div,integral_finsetSum univ (fun x _ => hg x)]

end SmallCaps.Grid

