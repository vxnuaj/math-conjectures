import EvenKhintchine.Gaussian

noncomputable section
namespace EK.Transition
open Real MeasureTheory Set
variable {m k : ℕ} {f : ℝ → ℝ} {u p b C : ℝ}

def drift := ∫ x : ℝ, |x| * exp (-(x^2)/32)

private theorem drift_int : Integrable (fun x : ℝ => |x| * exp (-(x^2)/32)) := by
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/32)).abs
  simpa only [abs_mul,abs_of_pos (exp_pos _),show ∀ x : ℝ, -(1/32)*x^2=-(x^2)/32 by
    intro;ring] using hi

theorem drift_nn : 0 ≤ drift := integral_nonneg fun _ => by positivity

theorem center_ge (k : ℕ) : 1 ≤ center k := by
  unfold center;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k,pi_gt_three]

theorem lobe_ge (h : u ∈ lobe k) : 1 ≤ u :=
  (edge_one _).trans h.1.le

theorem wt_range (hp : 2 ≤ p) (hu : 1 ≤ u) : Minor.wt p u ∈ Icc (0:ℝ) 1 :=
  ⟨rpow_nonneg (by linarith) _,rpow_le_one_of_one_le_of_nonpos hu (by linarith)⟩

def phase (m k : ℕ) := ((-1:ℝ)^(k+1))^m

theorem phase_abs (m k : ℕ) : |phase m k| = 1 := by simp [phase,abs_pow]

theorem signed_lobe_eq (m k : ℕ) (u : ℝ) : signed m u = cos (u-center k)^m * phase m k := by
  have he := cos_add_nat_mul_pi (u-center k) (k+1)
  change cos (u-center k+center k) = (-1:ℝ)^(k+1)*cos (u-center k) at he
  rw [sub_add_cancel] at he
  rw [signed,he,mul_pow,mul_comm,phase]

theorem power_lobe_eq (m : ℕ) (h : u ∈ lobe k) :
    power m 1 u = cos (u-center k)^m := by
  have hv := (lobe_mem h).2
  have hn : 0 ≤ cos (u-center k) := cos_nonneg_of_mem_Icc (abs_le.mp hv)
  rw [power,one_mul,← abs_pow,← signed,signed_lobe_eq m k,abs_mul,phase_abs,abs_pow,
    abs_of_nonneg hn,mul_one]

theorem cell_error (hm : 0 < m) (hf : Measurable f) (hC : 0 ≤ C)
    (he : ∀ u ∈ lobe k, |f u - cos (u-center k)^m*b| ≤
      C * |u-center k| * exp (-((m:ℝ)*(u-center k)^2)/32)) :
    |cell m k f-J m*b| ≤ (C/√m) * drift := by
  have hs : 0 < √m := by positivity
  let g := fun t : ℝ => cos (t/√m)^m*b
  let F := fun t : ℝ => f (zoom m k t)
  let W := fun t : ℝ => |t| * exp (-(t^2)/32)
  have hg : IntegrableOn g (window m) := (Continuous.integrableOn_Icc
    (by unfold g;fun_prop)).mono_set Ioc_subset_Icc_self
  have hi := drift_int.integrableOn (s:=window m)
  have hd : ∀ᵐ t ∂(volume.restrict (window m)), ‖(F-g) t‖ ≤ (C/√m)*W t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (window m) from measurableSet_Ioc)] with t ht
    have hh := he _ (lobe_zoom hm k ht)
    simp only [zoom,add_sub_cancel_right,sq_scale hm,abs_div,abs_of_pos hs] at hh
    rw [norm_eq_abs]
    exact hh.trans_eq (by unfold W;ring)
  have hi' := hi.const_mul (C/√m)
  have hh := norm_integral_le_of_norm_le hi' hd
  have hj : IntegrableOn (F-g) (window m) := hi'.mono' (by unfold F g zoom;fun_prop) hd
  have hf' : IntegrableOn F (window m) := by simpa [IntegrableOn] using (hj.integrable.add hg.integrable)
  rw [cell_zoom hm k f,integral_indicator (show MeasurableSet (window m) from measurableSet_Ioc),
    J,← integral_mul_const,← integral_sub hf' hg,← norm_eq_abs]
  apply hh.trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral drift_int
    (Filter.Eventually.of_forall fun _ => by positivity)) (by positivity)

theorem weighted_cell_error (hm : 0 < m) (hp : p ∈ Icc (2:ℝ) 3)
    (hf : Measurable f) (hC : 0 ≤ C)
    (he : ∀ u ∈ lobe k, |f u - cos (u-center k)^m*b| ≤
      C * |u-center k| * exp (-((m:ℝ)*(u-center k)^2)/32)) :
    |cell m k (weigh p f)-J m*(Minor.wt p (center k)*b)| ≤
      ((C+4*|b|)/√m) * drift := by
  refine cell_error hm (by unfold weigh Minor.wt;fun_prop) (by positivity) ?_
  intro u hu
  let v := u-center k
  let G := exp (-((m:ℝ)*v^2)/32)
  have h1 : |Minor.wt p u| ≤ 1 := by
    rw [abs_of_nonneg (wt_range hp.1 (lobe_ge hu)).1];exact (wt_range hp.1 (lobe_ge hu)).2
  have h2 : |cos v^m| ≤ G := (Pattern.cos_power_bound m (lobe_mem hu).2).trans
    (exp_le_exp.mpr (by linarith [show 0 ≤ (m:ℝ)*(u-center k)^2 by positivity]))
  have h3 := wt_space hp (lobe_ge hu) (center_ge k)
  change |Minor.wt p u * f u - cos v^m*(Minor.wt p (center k)*b)| ≤ (C+4*|b|)*|v| * G
  rw [show Minor.wt p u * f u - cos v^m*(Minor.wt p (center k)*b) =
      Minor.wt p u * (f u - cos v^m*b) + (Minor.wt p u - Minor.wt p (center k))*cos v^m*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul _ b,abs_mul _ (cos v^m)]
  have hh : |f u-cos v^m*b| ≤ C * |v| * G := he u hu
  have ht : |Minor.wt p u-Minor.wt p (center k)| ≤ 4*|v| := h3
  linarith only [mul_le_mul h1 hh (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_right (mul_le_mul ht h2 (abs_nonneg _) (by positivity)) (abs_nonneg b)]
end EK.Transition
