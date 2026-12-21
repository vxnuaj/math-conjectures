import SmallCaps.Response

/-! Testing the tail at the endpoint of the comparison range rules out
low Boolean probe slopes at much smaller sizes. -/
noncomputable section
namespace SmallCaps
open Real Finset
variable {m j n : ℕ} {ε Λ C z : ℝ} {a : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}

theorem active_square (hs : s.card = m) (hc : cap a (u m)) :
    normSq a ≤ V m - 2*u m*(m*u m - mass s a) + (m*u m - mass s a)^2 + tail a s ^ 2 := by
  let d := fun i => u m - |a i|
  have hd (i : Fin n) : 0 ≤ d i := sub_nonneg.mpr (hc i)
  have he : (∑ i ∈ s, d i) = m*u m - mass s a := by
    simp [d,sum_sub_distrib,hs,mass]
  have hh : ∑ i ∈ s, d i^2 ≤ (m*u m - mass s a)^2 := by
    rw [← he,sq,Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f:=d) (fun j _ => hd j) hi) (hd i)
  simp only [d,sub_sq,sq_abs,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    hs,← mul_sum] at hh
  rw [normSq,← s.sum_add_sum_compl,tail,sq_sqrt (by positivity),V_formula]
  unfold mass at *
  linarith only [hh]

theorem probe_fixed (ho : Odd m) (hΛ : 1 ≤ Λ) (stop : Stop Λ)
    (hC : large ≤ C) (hl : Λ ≤ C) (hs : s.card = m) (hf : bounded f)
    (h : mass s (coeff f) ≤ corr m C) :
    tail (coeff f) s ≤ 2*C*(m*u m - mass s (coeff f)) := by
  have hC' := large_pos.trans_le hC
  have h₁ := reverse_mills ho hC
  have h₂ := mul_le_mul_of_nonneg_left h hC'.le
  rcases (show 0 ≤ tail (coeff f) s by unfold tail; positivity).eq_or_lt with h₀|h₀
  · linarith only [h₁,h₂,h₀,R_positive m C]
  have hh := (probe_le s C hf).trans_lt (probe_at hΛ stop ho hs h₀ hl)
  linarith only [h₁,h₂,hh]

theorem Band.defect_limit (w : Band m j ε) {A : ℝ} (hb : bandCut m j * M j ≤ A) :
    m*u m - A ≤ 2*ε*u m := by
  have hu := u_pos w.left.pos
  apply le_of_mul_le_mul_right _ hu
  have h₂ := mul_le_mul_of_nonneg_right hb hu.le
  unfold bandCut at h₂
  rw [mul_right_comm,div_mul_cancel₀ _ hu.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right
    (M_antitone_odd w.left w.right (by have := w.order; omega)) (M_pos w.left.pos).le
  have h₄ := w.gap
  have hv : (m:ℝ)*u m^2 = M m^2 := (V_formula m).symm
  unfold V at h₄
  linarith only [h₂,h₃,h₄,hv]

theorem probe_contradiction {d r u : ℝ} (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hu : 0 < u) (hs : 48*C^2*ε ≤ 1) (hd : 19/65*ε*u ≤ d) (hd' : d ≤ 2*ε*u)
    (hr : 0 ≤ r) (hr' : r ≤ 2*C*d) (hw : 2*u*d ≤ ε/2*u^2+d^2+r^2) : False := by
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h₁ : d^2 ≤ 1/500*u*d := by
    linarith only [mul_le_mul_of_nonneg_right hd' hp.le,
      mul_le_mul_of_nonneg_right he' (mul_nonneg hu.le hp.le)]
  have h₂ : r^2 ≤ 1/6*u*d := by
    have h₀ := (sq_le_sq₀ hr (hr.trans hr')).mpr hr'
    have h₃ := mul_le_mul_of_nonneg_right hd' (show 0 ≤ C^2*d by positivity)
    linarith only [h₀,h₃,mul_le_mul_of_nonneg_right hs (mul_nonneg hu.le hp.le)]
  linarith only [h₁,h₂,hw,mul_le_mul_of_nonneg_right hd hu.le,
    show 0 < ε*u^2 by positivity]

theorem Band.probe_sufficient (w : Band m j ε)
    (hΛ : 1 ≤ Λ) (stop : Stop Λ) (hC : large ≤ C) (hl : Λ ≤ C)
    (hsize : 48*C^2*ε ≤ 1) (hdist : ε ≤ 13/2*(1-response C))
    (hs : s.card = m) (hf : bounded f) (hc : cap (coeff f) (u m))
    (hw : V j ≤ W f) (hb : bandCut m j * M j ≤ mass s (coeff f)) :
    corr m C < mass s (coeff f) := by
  have hu := u_pos w.left.pos
  by_contra! h
  have hlower : 19/65*ε*u m ≤ m*u m - mass s (coeff f) := by
    linarith only [central_deficit w.left w.size_nineteen C,h,
      mul_le_mul_of_nonneg_right hdist hu.le]
  apply probe_contradiction w.pos w.small hu hsize hlower (w.defect_limit hb)
    (show 0 ≤ tail (coeff f) s by unfold tail; positivity)
    (probe_fixed w.left hΛ stop hC hl hs hf h)
  unfold W at hw
  linarith only [hw,active_square hs hc,w.half_gap]

end SmallCaps
