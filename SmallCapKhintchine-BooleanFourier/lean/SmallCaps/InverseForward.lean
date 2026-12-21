import SmallCaps.InverseConvert

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

def factor (A : Vec n) (B : ℝ) := c₀/4*(fourth A/B^2)

theorem Fit.factor_bounds (H : Fit A o B d) :
    1/8 ≤ factor A B ∧ factor A B ≤ 1 := by
  have hp := H.row.pos
  have hh : fourth A/B^2 ≤ 2 := (div_le_iff₀ (by positivity)).mpr H.mass.2.2
  unfold factor
  constructor
  · linarith only [mul_le_mul c_half H.ratio.1 zero_le_one c_bounds.2.2.le]
  linarith only [mul_le_mul c_bounds.2.1 hh (div_nonneg (fourth_pos H.unit).le (sq_nonneg B))
    zero_le_one]

theorem Fit.calibrate (H : Fit A o B d) :
    |defect o d/B-factor A B*endpointGap o A| ≤ 6000000000000*B := by
  have hp := H.row.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← abs_of_nonneg (sq_nonneg B),← abs_mul,abs_of_nonneg (sq_nonneg B),factor,
    show B^2*(defect o d/B-c₀/4*(fourth A/B^2)*endpointGap o A) =
      B*defect o d-c₀/4*fourth A*endpointGap o A by field_simp]
  linarith only [H.gap_scale]

theorem Fit.loss_bounds (H : Fit A o B d) :
    loss o d B ≤ endpointGap o A + 100000000000000*√(fourth A) ∧
    endpointGap o A ≤ 8*loss o d B + 50000000000000*√(fourth A) := by
  obtain ⟨hl,hu⟩ := abs_le.mp H.calibrate
  obtain ⟨hf,hg⟩ := H.factor_bounds
  have hp := H.row.pos
  have hd := div_nonneg (defect_nonneg o d) hp.le
  have h1 : 0 ≤ endpointGap o A+50000000000000*B := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < factor A B by linarith only [hf])
    linarith only [hu,hd,hp,mul_le_mul_of_nonneg_right hf hp.le]
  unfold loss
  constructor
  · linarith only [mul_le_of_le_one_left h1 hg,hu,hp,H.B_le,
      mul_nonneg (show 0 ≤ factor A B by linarith only [hf]) hp.le]
  rcases le_total (endpointGap o A) 0 with h|h
  · linarith only [h,hp,hd,H.B_le]
  linarith only [hl,mul_le_mul_of_nonneg_right hf h,hp,H.B_le]


theorem Fit.locate (H : Fit A o B d) :
    ∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧
      phaseCost o A r p ≤ 500000000000000*loss o d B := by
  rcases le_total (loss o d B) (1/100000000000000) with hs|hs
  · obtain ⟨a,p,h⟩ := H.row.locate hs
    refine ⟨B/a,div_pos H.row.pos (by linarith only [h.bounds.1]),p,h.good,?_⟩
    linarith only [H.cost h,H.row.paid o,H.row.pos]
  obtain ⟨p,hp,h⟩ := H.simple
  exact ⟨1,zero_lt_one,p,hp,by linarith only [hs,h]⟩

/-- Both endpoint deficits force a lattice approximation of the prescribed parity.
The even Euclidean error occurs to the first power. -/
theorem forward {C : ℝ} (hc : 500000000000000 ≤ C) (hn : normSq A = 1)
    (hu : fourth A ≤ 1/10000) (o : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∃ p : Fin n → ℤ, phaseParity o p ∧
      phaseCost o A r p ≤ C*(endpointGap o A + C*√(fourth A)) := by
  obtain ⟨B,d,H⟩ := choose_scale o hn hu
  obtain ⟨r,hr,p,hp,h⟩ := H.locate
  refine ⟨r,hr,p,hp,h.trans (mul_le_mul hc ?_
    (H.row.pos.le.trans (H.row.paid o)) (by linarith only [hc]))⟩
  linarith only [H.loss_bounds.1,mul_le_mul_of_nonneg_right hc (sqrt_nonneg (fourth A)),
    sqrt_nonneg (fourth A)]

end SmallCaps.QI

