import SmallCaps.TailMain

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def bandTerm (a : Vec n) (t h v : ℝ) := (bandWeight t h v * psi a t v).re
def edgeCurve (v : ℝ) := ‖gm 1 edgeRate v‖

theorem edgeCurve_int : Integrable edgeCurve :=
  (gm_integrable edgeRate_pos 1).norm

theorem bandTerm_cont (H : Band a t h) : Continuous (bandTerm a t h) :=
  Complex.continuous_re.comp ((band_cont H.tpos H.pos).mul (psi_cont a t))

theorem main_int (a : Vec n) (ht : 0 < t) (h : ℝ) : Integrable (mainTerm a t h) :=
  ((modBell_int ht).add (bell_integrable.const_mul _)).add (bell_sq_integrable.const_mul _)

theorem main_eval (a : Vec n) (ht : 0 < t) (h : ℝ) :
    (∫ v, mainTerm a t h v) = mass0*(mills t + adj t h + shift a t) := by
  unfold mainTerm mills
  have hi : Integrable (fun v => modBell t v + adj t h * bell v) :=
    (modBell_int ht).add (bell_integrable.const_mul _)
  rw [integral_add hi
    (bell_sq_integrable.const_mul _),integral_add (modBell_int ht) (bell_integrable.const_mul _),
    integral_const_mul,integral_const_mul,bell_integral,bell_sq_integral,← modMass]
  have hm := mass0_pos
  field_simp

theorem main_even (a : Vec n) (t h v : ℝ) : mainTerm a t h (-v) = mainTerm a t h v := by
  simp only [mainTerm,modBell,weight_norm,bell,neg_sq]

theorem size_h2 (H : Band a t h) : t*h^2 ≤ 13*remainder a t := by
  have ht := H.tpos
  rw [remainder,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [H.size]

theorem main_size (H : Band a t h) (v : ℝ) :
    |mainTerm a t h v| ≤ (2+v^2)*bell v := by
  have ht := H.tpos
  have hb := bell_pos v
  have hs : |shift a t| ≤ 1 := by
    apply (shift_size H).2.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [H.large,H.bound]
  have hj : adj t h ≤ 1 :=
    (adj_le H).trans ((div_le_iff₀ ht).mpr (by linarith only [H.large]))
  have he : modBell t v + adj t h * bell v ≤ 2*bell v := by
    unfold modBell
    linarith only [mul_le_mul_of_nonneg_right (weight_le ht v) hb.le,
      mul_le_mul_of_nonneg_right hj hb.le]
  unfold mainTerm
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (add_nonneg (modBell_nonneg t v) (mul_pos (adj_pos H) hb).le),abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg v) hb.le),add_mul]
  exact add_le_add he (mul_le_of_le_one_left (by positivity) hs)

theorem main_far (H : Band a t h) (hv : 1/100 ≤ h*v) :
    |mainTerm a t h v| ≤ 260000 * remainder a t * curve v := by
  have hr := rem_pos H
  have hh : h^2 ≤ 13*remainder a t :=
    (le_mul_of_one_le_left (sq_nonneg h) (by linarith only [H.large] : 1 ≤ t)).trans (size_h2 H)
  have hp : 1 ≤ 130000*remainder a t*v^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hv 2,mul_le_mul_of_nonneg_right hh (sq_nonneg v)]
  apply (main_size H v).trans
  rw [curve,← mul_assoc]
  apply mul_le_mul _ (exp_le_exp.mpr (by linarith only [sq_nonneg v])) (bell_pos _).le (by positivity)
  linarith only [hp,mul_le_mul_of_nonneg_right hp (sq_nonneg v),hr,show 0 ≤ remainder a t*v^4 by positivity]

theorem edge_cmp (H : Band a t h) (hv : 1/100 ≤ h*v) (hu : h*v ≤ π) :
    |bandTerm a t h v| ≤ 84000*remainder a t*edgeCurve (π/h-v) := by
  have hw : 0 ≤ π/h-v := sub_nonneg.mpr ((le_div_iff₀ H.pos).mpr (by rwa [mul_comm]))
  have ht := H.tpos
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  apply (mul_le_mul (band_edge H hv hu) (psi_edge H hv hu) (norm_nonneg _) (by positivity)).trans
  rw [edgeCurve,gm,pow_one,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw (exp_pos _).le),
    neg_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_right _ hw
  linarith only [size_h2 H,rem_pos H]

theorem integral_charge {f g : ℝ → ℝ} {c : ℝ} (hxy : x ≤ y)
    (hi : IntervalIntegrable f volume x y) (hg : Integrable g) (hc : 0 ≤ c)
    (hp : ∀ v, 0 ≤ g v) (hm : ∀ v ∈ Set.Icc x y, |f v| ≤ c*g v) :
    |∫ v in x..y, f v| ≤ c*∫ v, g v := by
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hxy).trans
  apply (intervalIntegral.integral_mono_on hxy hi.norm (hg.const_mul c).intervalIntegrable
    (fun v hv => by rw [Real.norm_eq_abs]; exact hm v hv)).trans
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (full_bound hxy hg hp) hc

end SmallCaps.GV

