import SmallCaps.SwitchTrap

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def point (j : ℕ) := 2*(j:ℝ)+1

theorem point_pos (j : ℕ) : 0 < point j := by unfold point; positivity

theorem point_step (j : ℕ) : point (j+1) = point j+2 := by unfold point; push_cast; ring

def grid (t : ℝ) (j : ℕ) := φ (t*point j)

def gridGap (t : ℝ) (l : ℕ) :=
  response (t*point l)-2*t*grid t l - 4*t*∑ j ∈ range l, grid t j

theorem gridGap_step (t : ℝ) (l : ℕ) : gridGap t (l+1) - gridGap t l =
    error (t*point l) (t*point (l+1)) := by
  unfold gridGap error grid
  rw [sum_range_succ,point_step]
  ring

theorem grid_stats (ht : 0 < t) :
    Summable (grid t) ∧ 4*t*(∑' j : ℕ, grid t j) < 1 := by
  let a := t^2/(2*π)
  have ha : 0 < a := by unfold a; positivity
  have he : grid t = fun j => gauss a (2*j+1) / √(2*π) := by
    ext j
    unfold grid φ gauss point a
    push_cast
    congr 2
    field_simp
  rw [he]
  refine ⟨(odd_series ha).div_const _,?_⟩
  rw [tsum_div_const]
  have hh := odd_under ha
  rw [show √a = t / √(2*π) by unfold a; rw [sqrt_div (by positivity),sqrt_sq ht.le]] at hh
  unfold oddSum at hh
  field_simp at hh ⊢
  linarith only [hh]

theorem gridGap_limit (ht : 0 < t) :
    Tendsto (gridGap t) atTop (𝓝 (1-4*t*∑' j : ℕ, grid t j)) := by
  have hp : Tendsto (fun j : ℕ => t*point j) atTop atTop := by
    unfold point
    exact Tendsto.const_mul_atTop ht (tendsto_atTop_add_const_right _ _
      (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_natCast_atTop_atTop))
  have hg := (grid_stats ht).1
  have hf := (response_limit.comp hp).sub (hg.tendsto_atTop_zero.const_mul (2*t))
  unfold gridGap
  simpa [Function.comp_def] using
    hf.sub ((hg.hasSum_iff_tendsto_nat.mp hg.hasSum).const_mul (4*t))

theorem gridGap_first (ht : 0 < t) (hl : t*point l ≤ 1) : 0 < gridGap t l := by
  induction l with
  | zero =>
    simpa [gridGap,point,grid] using sub_pos.mpr (center_pos ht)
  | succ l ih =>
    have h1 : t*point l ≤ t*point (l+1) := by rw [point_step]; linarith
    have hh := error_left (mul_pos ht (point_pos l)).le h1 hl
    rw [← gridGap_step] at hh
    exact (ih (h1.trans hl)).trans_le (sub_nonneg.mp hh)

theorem gridGap_pos (ht : 0 < t) (l : ℕ) : 0 < gridGap t l := by
  rcases le_total (t*point l) 1 with h|h
  · exact gridGap_first ht h
  have hl : ∀ j, l ≤ j → gridGap t j ≤ gridGap t l := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have he : 1 ≤ t*point j := h.trans (mul_le_mul_of_nonneg_left
        (by unfold point; gcongr) ht.le)
      have hd := error_right he (show t*point j ≤ t*point (j+1) by rw [point_step]; linarith)
      rw [← gridGap_step] at hd
      exact (sub_nonpos.mp hd).trans ih
  exact (sub_pos.mpr (grid_stats ht).2).trans_le (le_of_tendsto (gridGap_limit ht)
    ((eventually_ge_atTop l).mono hl))

end SmallCaps.Switch

