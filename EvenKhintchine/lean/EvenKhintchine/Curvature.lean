import EvenKhintchine.Cube

/-! A cubic lower Taylor bound. Its curvature is the tangent at R
to the second derivative of the power. -/
noncomputable section
namespace EK.Cube
open Real Set

def curvature (R r : ℝ) := r*(r-1)*R^(r-2)/2
def correction (R r : ℝ) := (2-r)/(3*R)

variable {R r x y : ℝ}

theorem curvature_pos (hR : 0 < R) (hr : 1 < r) : 0 < curvature R r := by
  have := sub_pos.mpr hr
  unfold curvature;positivity

theorem tangent_power (hR : 0 < R) (hr : r ≤ 2) (hx : 0 < x) :
    R^(r-2)*(1 + 3*correction R r*(R-x)) ≤ x^(r-2) := by
  rw [mul_comm,← le_div_iff₀ (by positivity),← div_rpow hx.le hR.le,
    rpow_def_of_pos (by positivity)]
  apply le_trans _ (add_one_le_exp _)
  unfold correction
  have h := mul_le_mul_of_nonpos_right (log_le_sub_one_of_pos
    (show 0 < x/R by positivity)) (sub_nonpos.mpr hr)
  field_simp at h ⊢
  linarith only [h]

private theorem lower_at_zero {f g : ℝ → ℝ}
    (hy : 0 ≤ y) (hx : 0 ≤ x) (hz : f y = 0) (hz' : g y = 0)
    (h : ∀ t, 0 ≤ t → HasDerivAt f (g t) t) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 < t → ∃ u, 0 ≤ u ∧ HasDerivAt g u t) : 0 ≤ f x := by
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).choose_spec.2.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨u,hu,hu'⟩ := hd t ht
      exact hu'.deriv.symm ▸ hu
  rw [← hz]
  rcases le_total y x with hl|hl
  · have he : MonotoneOn f (Ici y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici y)
      · exact fun t ht => (h t (hy.trans ht)).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun t ht => (h t (hy.trans (le_of_lt ht))).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        have ht' := hy.trans (le_of_lt ht)
        rw [(h t ht').deriv,← hz']
        exact hm hy ht' (le_of_lt ht)
    exact he (mem_Ici.mpr le_rfl) hl hl
  · have he : AntitoneOn f (Icc 0 y) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 y)
      · exact fun t ht => (h t ht.1).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun t ht => (h t ht.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(h t ht.1.le).deriv]
        exact (hm ht.1.le hy ht.2.le).trans_eq hz'
    exact he ⟨hx,hl⟩ ⟨hy,le_rfl⟩ hl

theorem power_remainder (hR : 0 < R) (hr : 1 < r) (hu : r ≤ 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y^r + r*y^(r-1)*(x-y) + curvature R r *
      ((x-y)^2 + correction R r*(3*R*(x-y)^2 - (x-y)^2*x - 2*((x-y)^2*y))) ≤ x^r := by
  let a := curvature R r
  let b := correction R r
  let f := fun t : ℝ => t^r-y^r-r*y^(r-1)*(t-y)-a*((t-y)^2*(1+b*(3*R-t-2*y)))
  let g := fun t : ℝ => r*t^(r-1)-r*y^(r-1)-a*(2*(t-y)*(1+b*(3*R-t-2*y))-b*(t-y)^2)
  have h : ∀ t, 0 ≤ t → HasDerivAt f (g t) t := by
    intro t _
    have hd := (hasDerivAt_id' t).sub_const y
    have hg := ((hd.pow 2).mul (((((hasDerivAt_id' t).const_sub (3*R)).sub_const
      (2*y)).const_mul b).const_add 1)).const_mul a
    convert! (((hasDerivAt_rpow_const (x:=t) (p:=r) (Or.inr hr.le)).sub_const
      (y^r)).sub (hd.const_mul (r*y^(r-1)))).sub hg using 1
    simp only [g,Pi.pow_apply];ring
  have h' : ∀ t, 0 < t → ∃ u, 0 ≤ u ∧ HasDerivAt g u t := by
    intro t ht
    refine ⟨r*(r-1)*t^(r-2)-2*a*(1+3*b*(R-t)),?_,?_⟩
    · unfold a b curvature
      linarith only [mul_le_mul_of_nonneg_left (tangent_power hR hu ht)
        (show 0 ≤ r*(r-1) by nlinarith)]
    · have hd := (hasDerivAt_id' t).sub_const y
      have hg := (((hd.const_mul 2).mul (((((hasDerivAt_id' t).const_sub (3*R)).sub_const
        (2*y)).const_mul b).const_add 1)).sub ((hd.pow 2).const_mul b)).const_mul a
      convert! (((hasDerivAt_rpow_const (x:=t) (p:=r-1) (Or.inl ht.ne')).const_mul r).sub_const
        (r*y^(r-1))).sub hg using 1
      rw [show r-1-1 = r-2 by ring];ring
  have hc : ContinuousOn g (Ici 0) := by
    unfold g
    fun_prop (disch := first | positivity | right; linarith)
  have he := lower_at_zero hy hx (f:=f) (g:=g) (by simp [f]) (by simp [g]) h hc h'
  unfold f a b at he
  linarith only [he]
end EK.Cube
