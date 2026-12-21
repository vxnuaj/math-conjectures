import SmallCaps.TailPieces

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

def budget := 2*((5000000000+260000) * (∫ v, curve v) + 84000 * (∫ v, edgeCurve v))

theorem budget_nn : 0 ≤ budget := by
  have hc : 0 ≤ ∫ v, curve v := integral_nonneg fun v => (curve_pos v).le
  have he : 0 ≤ ∫ v, edgeCurve v := integral_nonneg fun v => norm_nonneg _
  unfold budget
  positivity

theorem band_mid_charge (H : Band a t h) :
    |(∫ v in (0:ℝ)..(1/100)/h, bandTerm a t h v) -
      ∫ v in (0:ℝ)..(1/100)/h, mainTerm a t h v| ≤
      5000000000 * remainder a t * ∫ v, curve v := by
  have hh := H.pos
  have hp := rem_pos H
  have hi := (bandTerm_cont H).intervalIntegrable (μ := volume) 0 ((1/100)/h)
  have hj : IntervalIntegrable (mainTerm a t h) volume 0 ((1/100)/h) :=
    (main_int a H.tpos h).intervalIntegrable
  rw [← intervalIntegral.integral_sub hi hj]
  apply integral_charge (by positivity) (hi.sub hj) curve_int (by positivity)
    (fun v => (curve_pos v).le)
  intro v hv
  exact mid_cmp H hv.1 (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hv.2)

theorem band_edge_charge (H : Band a t h) :
    |∫ v in (1/100)/h..π/h, bandTerm a t h v| ≤
      84000 * remainder a t * ∫ v, edgeCurve v := by
  have hh := H.pos
  have hp := rem_pos H
  have he : (1/100)/h ≤ π/h := div_le_div_of_nonneg_right
    (by linarith only [pi_gt_three]) hh.le
  rw [← integral_sub_left_eq_self edgeCurve volume (π/h)]
  apply integral_charge he ((bandTerm_cont H).intervalIntegrable _ _)
    (edgeCurve_int.comp_sub_left _) (by positivity) (fun v => norm_nonneg _)
  intro v hv
  exact edge_cmp H (by rw [mul_comm]; exact (div_le_iff₀ hh).mp hv.1)
    (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hv.2)

theorem main_charge (H : Band a t h) {R : ℝ} (hR : (1/100)/h ≤ R) :
    |∫ v in (1/100)/h..R, mainTerm a t h v| ≤
      260000 * remainder a t * ∫ v, curve v := by
  have hp := rem_pos H
  apply integral_charge hR (main_int a H.tpos h).intervalIntegrable curve_int (by positivity)
    (fun v => (curve_pos v).le)
  intro v hv
  exact main_far H (by rw [mul_comm]; exact (div_le_iff₀ H.pos).mp hv.1)

theorem charge_interval (H : Band a t h) {R : ℝ} (hR : (1/100)/h ≤ R) :
    |bandIntegral a t h - ∫ v in -R..R, mainTerm a t h v| ≤ budget * remainder a t := by
  let f := mainTerm a t h
  let g := bandTerm a t h
  have hi (x y : ℝ) : IntervalIntegrable f volume x y := (main_int a H.tpos h).intervalIntegrable
  have hj (x y : ℝ) : IntervalIntegrable g volume x y := (bandTerm_cont H).intervalIntegrable _ _
  have hl : (∫ v in -R..0, f v) = ∫ v in (0:ℝ)..R, f v := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := R) f
    simp only [f,main_even,neg_zero] at he
    exact he.symm
  change |2*(∫ v in (0:ℝ)..π/h, g v) - ∫ v in -R..R, f v| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 R),hl,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 ((1/100)/h)) (hi _ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hj 0 ((1/100)/h)) (hj _ (π/h))]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (band_mid_charge H)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (band_edge_charge H)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (main_charge H hR)
  unfold f g budget
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,h₆],by linarith only [h₂,h₄,h₅]⟩

theorem band_integral (H : Band a t h) :
    |bandIntegral a t h - mass0*(mills t + adj t h + shift a t)| ≤ budget * remainder a t := by
  rw [← main_eval a H.tpos h]
  have he := intervalIntegral_tendsto_integral (main_int a H.tpos h)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  apply le_of_tendsto ((tendsto_const_nhds.sub he).abs)
  filter_upwards [eventually_ge_atTop ((1/100)/h)] with R hR
  exact charge_interval H hR

end SmallCaps.GV

