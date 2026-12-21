import SmallCaps.BoundaryRipple

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem lever_lim (ht : Tendsto sₙ F atTop)
    (hl : Tendsto (fun i => (kₙ i:ℝ)/sₙ i) F (𝓝 b)) :
    Tendsto (fun i => leverage (kₙ i)/sₙ i^3) F (𝓝 (b^3)) := by
  have he := (hl.pow 3).sub (hl.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp ht))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [leverage,Function.comp_apply]
  field_simp

theorem ripple_low_lim (ht : Tendsto sₙ F atTop) :
    Tendsto (fun i => (rippleLow (sₙ i)-4/3)/sₙ i) F (𝓝 (2*twinRoot)) := by
  have hs := (tendsto_pow_atTop (by decide : 4≠0)).comp ht
  have hv := (hs.const_div_atTop 6).const_add 1
  rw [add_zero] at hv
  have he := (hv.inv₀ one_ne_zero).const_mul (2*twinRoot)
  have hh := he.sub (ht.const_div_atTop (4/3))
  rw [inv_one,mul_one,sub_zero] at hh
  apply hh.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp only [rippleLow,Function.comp_apply]
  field_simp

theorem ripple_high_lim (ht : Tendsto sₙ F atTop) :
    Tendsto (fun i => (rippleHigh (sₙ i)+4/3)/sₙ i) F (𝓝 (2*twinRoot)) := by
  have hb := twinRoot_pos
  have hl := lever_lim ht (round_floor ht hb)
  have hs := (tendsto_pow_atTop (by decide : 4≠0)).comp ht
  have hv := (hs.const_div_atTop 6).const_add 2
  have he := (hv.div (hl.const_mul 2) (by positivity)).add (ht.const_div_atTop (4/3))
  rw [add_zero,add_zero,show 2/(2*twinRoot^3)=2*twinRoot by
    field_simp; linarith only [twinRoot_four]] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),floor_large ht hb 2] with i hi hk
  have hu : 0 < leverage ⌊twinRoot*sₙ i⌋₊ := by linarith only [(lever_bounds hk).2]
  simp only [rippleHigh,Function.comp_apply,Pi.div_apply]
  field_simp

/-- Sharp secondary oscillation in the positive even boundary function,
including exact contact with the leading term at each resonance. -/
theorem even_ripple (hc : 0 < c) :
    ∀ᶠ s : ℝ in atTop,
      4/3*s^4+(2*twinRoot-c)*s*residueH (s^4) ≤ boundary false (s^8) ∧
      boundary false (s^8) ≤ 4/3*s^4+(2*twinRoot+c)*s*residueH (s^4) := by
  have hl := ripple_low_lim (show Tendsto (fun s : ℝ => s) atTop atTop from tendsto_id)
  have hh := ripple_high_lim (show Tendsto (fun s : ℝ => s) atTop atTop from tendsto_id)
  have hb := twinRoot_pos
  filter_upwards [eventually_gt_atTop 0,floor_large (show Tendsto (fun s : ℝ => s) atTop atTop from tendsto_id) hb 2,
      hl.eventually (lt_mem_nhds (by linarith only [hc] : 2*twinRoot-c < 2*twinRoot)),
      hl.eventually (lt_mem_nhds (by positivity : 0 < 2*twinRoot)),
      hh.eventually (gt_mem_nhds (by linarith only [hc] : 2*twinRoot < 2*twinRoot+c))]
    with s hs hk he hf hu
  rw [lt_div_iff₀ hs] at he hf
  rw [div_lt_iff₀ hs] at hu
  have hr : 0 ≤ residueH (s^4) := abs_nonneg _
  exact ⟨le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he.le hr))
    (boundary_residue_lo hs.le (by linarith only [hf])),
    (boundary_residue_hi hs.le hk).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu.le hr))⟩

end SmallCaps.Grid

