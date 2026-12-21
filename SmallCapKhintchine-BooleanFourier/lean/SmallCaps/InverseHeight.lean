import SmallCaps.InverseGrid

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def weight (t : ℝ) := max 0 (tent (1/4) t)
def height (o : Bool) (d : Vec n) (p : Fin n → ℤ) (a : ℝ) :=
  penalty o p * exp (-(π^2*normSq (dev d p a)/2))
def score (o : Bool) (d : Vec n) (p : Fin n → ℤ) (a : ℝ) := height o d p a * weight (offset a)

theorem weight_bounds (t : ℝ) : 0 ≤ weight t ∧ weight t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (tent_le (by norm_num) _)⟩

theorem tent_slide (u t : ℝ) :
    tent (1/4) t ≤ weight u + 4*|t-u| := by
  have h : tent (1/4) u ≤ weight u := le_max_right _ _
  unfold tent at h ⊢
  linarith only [h,(abs_le.mp (abs_abs_sub_abs_le_abs_sub t u)).1]

theorem height_bounds (o : Bool) (d : Vec n) (p : Fin n → ℤ) (a : ℝ) :
    0 ≤ height o d p a ∧ height o d p a ≤ penalty o p ∧
    height o d p a ≤ exp (-(π^2*normSq (dev d p a)/2)) := by
  have hn := nn (dev d p a)
  obtain ⟨hp,hq⟩ := penalty_bounds o p
  exact ⟨mul_nonneg hp (exp_pos _).le,mul_le_of_le_one_right hp
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
    mul_le_of_le_one_left (exp_pos _).le hq⟩

theorem score_bounds (o : Bool) (d : Vec n) (p : Fin n → ℤ) (a : ℝ) :
    0 ≤ score o d p a ∧ score o d p a ≤ height o d p a ∧
    score o d p a ≤ weight (offset a) ∧ score o d p a ≤ 1 := by
  obtain ⟨hp,hq⟩ := weight_bounds (offset a)
  obtain ⟨hl,hu,_⟩ := height_bounds o d p a
  have hh := mul_le_of_le_one_left hp (hu.trans (penalty_bounds o p).2)
  exact ⟨mul_nonneg hl hp,mul_le_of_le_one_right hl hq,hh,hh.trans hq⟩

theorem Anchor.slide (h : Anchor d z p) (H : Row d B) (he : orth d (dev d p a))
    (ht : t ∈ box) (hh : |t-z| ≤ √B/20) (o : Bool) :
    sign o*(tent (1/4) t*cubeCos d (π+t)) ≤
      score o d p a*normal B (offset a) t + 84*fee B (offset a) t := by
  have h1 := h.signed H hh o
  rw [H.error_energy he,show ∀ x y : ℝ, -((x+y)/2) = -(y/2)+ -(x/2) by intros; ring,
    exp_add,← mul_assoc] at h1
  change _ ≤ height o d p a * normal B (offset a) t at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (tent_pos (by norm_num : (0:ℝ) < 1/4) ht)
  obtain ⟨hl,hu,_⟩ := height_bounds o d p a
  have h3 := mul_le_mul_of_nonneg_right (tent_slide (offset a) t)
    (mul_nonneg hl (normal_pos B (offset a) t).le)
  have h4 := mul_le_of_le_one_right (abs_nonneg (t-offset a)) (hu.trans (penalty_bounds o p).2)
  unfold score
  linarith only [h2,h3,mul_le_mul_of_nonneg_right h4 (normal_pos B (offset a) t).le,
    normal_linear H.pos (offset a) t]


theorem Anchor.weighted (h : Anchor d z p) (H : Row d B) (he : orth d (dev d p a))
    (o : Bool) (t : ℝ) (ht : t ∈ box) :
    sign o*(tent (1/4) t*cubeCos d (π+t)) ≤
      score o d p a*normal B (offset a) t + 500000*fees B z (offset a) 0 t := by
  obtain ⟨h1,h2,_⟩ := fee_mem H.pos z (offset a) 0 t
  rcases le_total |t-z| (√B/20) with hh|hh
  · linarith only [h.slide H he ht hh o,h2,fee_pos H.pos (offset a) t]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_sign,one_mul,abs_mul,
    abs_of_nonneg (tent_pos (by norm_num : (0:ℝ) < 1/4) ht)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (tent_le (by norm_num) _))
  linarith only [h.localize H ht,narrow H.pos hh,h1,
    mul_nonneg (score_bounds o d p a).1 (normal_pos B (offset a) t).le]

theorem Anchor.integrate (h : Anchor d z p) (H : Row d B) (he : orth d (dev d p a))
    (o : Bool) :
    sign o*average d (1/4) π ≤ score o d p a*(B*Tilt.mass0)+6000000*B^2 := by
  have hc : Continuous (fun t => sign o*(tent (1/4) t*cubeCos d (π+t))) :=
    continuous_const.mul ((tent_cont _).mul ((cubeCos_cont d).comp
      (continuous_const.add continuous_id')))
  have hw := budget_upper hc H.pos (by norm_num : (0:ℝ) < 1/4)
    (score_bounds o d p a).1 (by norm_num : (0:ℝ) ≤ 500000) (h.weighted H he o)
  rw [intervalIntegral.integral_const_mul] at hw
  unfold average
  linarith only [hw]

def loss (o : Bool) (d : Vec n) (B : ℝ) := defect o d/B+B

theorem Row.paid (H : Row d B) (o : Bool) : B ≤ loss o d B :=
  le_add_of_nonneg_left (div_nonneg (defect_nonneg _ _) H.pos.le)

theorem Anchor.bound (h : Anchor d z p) (H : Row d B) (he : orth d (dev d p a))
    (o : Bool) :
    1-score o d p a ≤ 100000000000*loss o d B := by
  have hf := h.integrate H he o
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass_lo H.pos.le)
    (sub_nonneg.mpr (score_bounds o d p a).2.2.2)
  apply le_of_mul_le_mul_left _ H.pos
  unfold loss
  have hh := mul_div_cancel₀ (defect o d) H.pos.ne'
  linarith only [hf,hw,H.central_average (Or.inl rfl),average_gap d o,hh,sq_nonneg B,
    defect_nonneg o d]

end SmallCaps.QI

