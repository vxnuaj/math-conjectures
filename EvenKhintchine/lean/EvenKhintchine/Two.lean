import EvenKhintchine.Moment

noncomputable section
namespace EK

private lemma two_formula (a : Fin 2 → ℝ) (p : ℝ) :
    moment a p = (((a 0 + a 1)^2) ^ (p/2) + ((a 0 - a 1)^2) ^ (p/2))/2 := by
  have hh (x : ℝ) : (x^2) ^ (p/2) = |x| ^ p := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num; rw [show 2 * (p / 2) = p by ring]
  unfold moment
  rw [hh, hh, ← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp [value, Fin.sum_univ_two, sign, finTwoArrowEquiv]
  rw [show -a 0 + a 1 = -(a 0 - a 1) by ring,
    show -a 0 + -a 1 = -(a 0 + a 1) by ring, abs_neg, abs_neg, sub_eq_add_neg]
  ring

private lemma line {x r : ℝ} (hr : 1 < r) (hx : 0 < x) (hy : x < 2) :
    x ^ r < (x/2) * (2:ℝ) ^ r := by
  have h := (strictConvexOn_rpow hr).2
    (show (2:ℝ) ∈ Set.Ici 0 by norm_num) (show (0:ℝ) ∈ Set.Ici 0 by simp)
    (by norm_num) (show 0 < x/2 by linarith) (show 0 < 1-x/2 by linarith)
    (by ring)
  simpa [smul_eq_mul, Real.zero_rpow (show r ≠ 0 by linarith)] using h

theorem flat_unit {n : ℕ} (hn : 0 < n) : ∑ i, flat n i ^ 2 = 1 := by
  simp [flat, Real.sq_sqrt, ne_of_gt hn]

theorem sharp_two (p : ℝ) (hp : 2 < p) : Sharp 2 p := by
  intro a ha
  by_cases hf : IsFlat a
  · exact ⟨(flat_eq hf p).le, fun _ => hf, fun _ => flat_eq hf p⟩
  rw [Fin.sum_univ_two] at ha
  have hn : (a 0)^2 ≠ (a 1)^2 := by
    intro he
    apply hf
    rw [← defect_zero]
    norm_num [defect, Fin.sum_univ_two, show (a 0)^2 = 1/2 by linarith,
      show (a 1)^2 = 1/2 by linarith]
  have hpos : 0 < (a 0 + a 1)^2 := sq_pos_of_ne_zero (by
    intro h
    exact hn (by rw [show a 0 = -a 1 by linarith, neg_sq]))
  have hneg : 0 < (a 0 - a 1)^2 := sq_pos_of_ne_zero (by
    intro h
    exact hn (by rw [sub_eq_zero.mp h]))
  have hs : (a 0 + a 1)^2 + (a 0 - a 1)^2 = 2 := by linarith
  have hflat : (flat 2 0 + flat 2 1)^2 = 2 := by
    have hu := flat_unit (n:=2) (by decide)
    rw [Fin.sum_univ_two] at hu
    unfold flat at *
    linarith
  have hlt : moment a p < moment (flat 2) p := by
    rw [two_formula, two_formula, hflat, show flat 2 0 - flat 2 1 = 0 from sub_self _,
      zero_pow (by decide : (2:ℕ) ≠ 0), Real.zero_rpow (show p/2 ≠ 0 by linarith)]
    have hr : 1 < p/2 := by linarith
    linarith [line hr hpos (by linarith), line hr hneg (by linarith),
      congrArg (fun x : ℝ => x * (2:ℝ)^(p/2)) hs]
  exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hf h).elim⟩

end EK
