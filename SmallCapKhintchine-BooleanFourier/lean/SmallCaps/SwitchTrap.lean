import SmallCaps.SwitchTheta

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def error (a b : ℝ) := response b-response a-(b-a)*(φ a+φ b)
def delta (a b : ℝ) := φ b-φ a+(b-a)*b*φ b

theorem error_deriv (a b : ℝ) : HasDerivAt (error a) (delta a b) b := by
  have hh := ((response_deriv b).sub_const (response a)).fun_sub
    (((hasDerivAt_id' b).sub_const a).fun_mul ((φ_deriv b).const_add (φ a)))
  convert hh using 1 <;> try rfl
  unfold delta
  ring

theorem delta_deriv (a b : ℝ) :
    HasDerivAt (delta a) ((b-a)*(1-b^2)*φ b) b := by
  have hh := ((φ_deriv b).sub_const (φ a)).fun_add
    ((((hasDerivAt_id' b).sub_const a).fun_mul (hasDerivAt_id' b)).fun_mul (φ_deriv b))
  convert hh using 1 <;> try rfl
  ring

theorem error_left (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 1) : 0 ≤ error a b := by
  have hd : MonotoneOn (delta a) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (delta_deriv a x).continuousAt).continuousOn
      (fun x _ => (delta_deriv a x).hasDerivWithinAt)
    intro x hx
    have hh : x ∈ Set.Icc a b := interior_subset hx
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hh.1)
      (by nlinarith [hh.1,hh.2])) (φ_pos _).le
  have he : MonotoneOn (error a) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (error_deriv a x).continuousAt).continuousOn
      (fun x _ => (error_deriv a x).hasDerivWithinAt)
    intro x hx
    have hh : x ∈ Set.Icc a b := interior_subset hx
    simpa [delta] using hd (Set.left_mem_Icc.mpr hb) hh hh.1
  simpa [error] using he (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb

theorem error_right (ha : 1 ≤ a) (hb : a ≤ b) : error a b ≤ 0 := by
  have hd : AntitoneOn (delta a) (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (delta_deriv a x).continuousAt).continuousOn
      (fun x _ => (delta_deriv a x).hasDerivWithinAt)
    intro x hx
    have hh : x ∈ Set.Icc a b := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1)
        (by nlinarith [hh.1])) (φ_pos _).le
  have he : AntitoneOn (error a) (Set.Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (error_deriv a x).continuousAt).continuousOn
      (fun x _ => (error_deriv a x).hasDerivWithinAt)
    intro x hx
    have hh : x ∈ Set.Icc a b := interior_subset hx
    simpa [delta] using hd (Set.left_mem_Icc.mpr hb) hh hh.1
  simpa [error] using he (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb

theorem center_pos (ht : 0 < t) : 2*t*φ t < response t := by
  let f := fun x => response x - 2*x*φ x
  have hd : ∀ x, HasDerivAt f (2*x^2*φ x) x := by
    intro x
    have he := (response_deriv x).fun_sub
      (((hasDerivAt_id' x).const_mul 2).fun_mul (φ_deriv x))
    convert he using 1 <;> try rfl
    ring
  have hh : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hp := Set.mem_Ioi.mp hx
    rw [(hd x).deriv]
    exact mul_pos (by positivity) (φ_pos _)
  have he := hh Set.self_mem_Ici (Set.mem_Ici.mpr ht.le) ht
  have hx : f 0 = 0 := by simp [f,response]
  rw [hx] at he
  exact sub_pos.mp he

end SmallCaps.Switch

