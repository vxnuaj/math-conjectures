import SmallCaps.FixedProbe

/-! Strict upper bounds on the shorter block for the enlarged band. -/
noncomputable section
namespace SmallCaps
open Real Finset

variable {m j n : ℕ} {ε Λ b θ t : ℝ} {a : Vec n} {s : Finset (Fin n)} {f : Cube n → ℝ}

structure BandWindow (ε Λ : ℝ) : Prop where
  one : 1 ≤ Λ
  size : 48*(max Λ large)^2*ε ≤ 1
  distance : ε ≤ 13/2 * (1 - response (max Λ large))

theorem Band.cut_pos (w : Band m j ε) : 0 < bandCut m j := by
  have h : V m < 4 * V j := by
    rw [V_formula m]
    linarith only [w.lower,mul_lt_mul_of_pos_right
      (show 4*ε < 3*(m:ℝ) by linarith only [w.small,w.one]) (sq_pos_of_pos (u_pos w.left.pos))]
  have hp := M_pos w.right.pos
  have e : M m < 2 * M j := by
    apply (sq_lt_sq₀ (M_pos w.left.pos).le (by positivity : 0 ≤ 2 * M j)).mp
    unfold V at h
    linarith only [h]
  exact div_pos (sub_pos.mpr e) (u_pos w.left.pos)

theorem Band.cut_sq (w : Band m j ε) : (m:ℝ) - bandCut m j ^ 2 ≤ 2*ε := by
  have hu := u_pos w.left.pos
  have he : bandCut m j * u m = 2 * M j - M m := div_mul_cancel₀ _ hu.ne'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
  rw [sub_mul, ← V_formula m, ← mul_pow, he]
  have h := w.gap
  unfold V at h ⊢
  linarith only [sq_nonneg (M m - M j),h]

theorem band_far_tail {p A b r C : ℝ} (hc : 1 ≤ C) (he : ε ≤ 1/1000)
    (hs : 48*C^2*ε ≤ 1) (hp : 1 ≤ p)
    (hb : 0 < b) (hA : 0 < A) (hr : 0 < r)
    (hcap : p*b^2 ≤ 1) (ha : A ≤ p*b) (hnear : p-A^2 ≤ 2*ε)
    (hy : r^2 ≤ 1 - p*b^2 + 2*b*(p*b-A)) :
    2*(p*b-A) ≤ b ∧ C ≤ (b-(p*b-A))/r := by
  have hp0 : 0 < p := by linarith
  have hab : A*b ≤ 1 := by linarith only [hcap,mul_le_mul_of_nonneg_right ha hb.le]
  have hL : p*b-A ≤ 2*ε*b := by
    linarith only [mul_le_mul_of_nonneg_right hnear hb.le,mul_le_mul_of_nonneg_left hab hA.le]
  have hl : 2*(p*b-A) ≤ b := by
    linarith only [hL,mul_le_mul_of_nonneg_right he hb.le,hb]
  have h1 : p*(1-p*b^2) ≤ 2*ε := by
    linarith only [hnear,(sq_le_sq₀ hA.le (mul_pos hp0 hb).le).mpr ha]
  have h2 : 1 ≤ 2*p*b^2 := by
    apply le_of_mul_le_mul_left _ hp0
    linarith only [h1,he,hp]
  have h3 : p*r^2 ≤ 6*ε := by
    have h3' := mul_le_mul_of_nonneg_left hL (mul_pos hp0 hb).le
    have he0 : 0 ≤ ε := by nlinarith only [h1,mul_nonneg hp0.le (sub_nonneg.mpr hcap)]
    linarith only [mul_le_mul_of_nonneg_left hy hp0.le,h1,h3',
      mul_le_mul_of_nonneg_left hcap he0]
  have h4 : 2*C*r ≤ b := by
    have hcp : 0 < C := by linarith
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2*C*r) hb.le).mp
    apply le_of_mul_le_mul_left _ hp0
    linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg C),hs,h2]
  exact ⟨hl,(le_div_iff₀ hr).mpr (by linarith only [hl,h4])⟩

theorem Band.probe_large (w : Band m j ε) (hg : 4*ε < 1-response (max Λ large)) {z : ℝ}
    (h : bandCut m j * M j ≤ corr m z) : max Λ large ≤ z := by
  have hu := u_pos w.left.pos
  have h1 := mul_le_mul_of_nonneg_right (corr_shortfall w.left z) hu.le
  have h2 := mul_le_mul_of_nonneg_right h hu.le
  unfold bandCut at h2
  rw [mul_right_comm,div_mul_cancel₀ _ hu.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_right
    (M_antitone_odd w.left w.right (by have := w.order; omega)) (M_pos w.left.pos).le
  have h4 := w.gap
  have hv : (m:ℝ)*u m^2 = M m^2 := (V_formula m).symm
  unfold V at h4
  by_contra! hz
  have hz' : 4*ε < 1 - response z := by
    linarith only [hg,response_increasing hz]
  linarith only [h1,h2,h3,h4,hv,mul_lt_mul_of_pos_right hz' (sq_pos_of_pos hu)]

theorem Band.probe_small (w : Band m j ε) {z : ℝ}
    (h : large ≤ z) : 2*z*R m z ≤ u (m+2) := by
  apply le_trans (R_small w.left h)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)+1)
  rw [u_step w.left]
  linarith only [mul_le_mul_of_nonneg_left w.one (u_pos w.left.pos).le,u_pos w.left.pos]

theorem Band.short_K_at (w : Band m j ε) (hΛ : 1 ≤ Λ)
    (hsize : 48*(max Λ large)^2*ε ≤ 1) (stop : Stop Λ)
    (hb : Kinterval m b) (hc : unitCap a b) (hs : s.card = m)
    (hlo : bandCut m j ≤ mass s a) : moment a < G m b := by
  have ho := w.left
  have hu := active_cap s hc.2
  rw [hs] at hu
  have hy := variance_budget s hc hs
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  have hb1 : (m:ℝ)*b^2 < 1 := by
    have hh := (lt_div_iff₀ (sqrt_pos_of_pos hm)).mp hb.2
    have hs' := (sq_lt_sq₀ (by positivity : 0 ≤ b * √(m:ℝ)) zero_le_one).mpr hh
    rw [mul_pow,sq_sqrt hm.le,one_pow,mul_comm] at hs'
    exact hs'
  have hr₀ := sqrt_pos_of_pos (sub_pos.mpr hb1)
  have hr : 0 < tail a s := by
    apply sqrt_pos_of_pos
    have hv := active_bound s hc.2
    have hm' := s.sum_add_sum_compl (fun i => a i ^ 2)
    have hh := hc.1
    unfold normSq at hh
    linarith only [hv,hm',hh,hb1,mul_le_mul_of_nonneg_left hu hbp.le]
  have hp' := w.cut_pos.trans_le hlo
  have hlower : (m:ℝ) - mass s a ^ 2 ≤ 2*ε :=
    (sub_le_sub_left ((sq_le_sq₀ w.cut_pos.le hp'.le).mpr hlo) _).trans w.cut_sq
  obtain ⟨hl,hz⟩ := band_far_tail (hΛ.trans (le_max_left _ _)) w.small hsize w.one
    hbp hp' hr hb1.le hu hlower hy
  have hz' := (le_max_left _ _).trans hz
  have hz'' := (max_le (hΛ.trans hz') ((le_max_right Λ large).trans hz) : max 1 large ≤ _)
  have hshift := shift ho hr hr₀ (sub_nonneg.mpr hu) hl
    (by rw [sq_sqrt (sub_pos.mpr hb1).le]; exact hy) hz''
  have hbound := compare_block hΛ stop ho hs (fun i _ => hc.2 i) hr rfl hz'
  unfold excess mass at hbound
  rw [G_eval hbp.le hr₀]
  dsimp only at hshift ⊢
  linarith only [hshift,hbound]

theorem Band.short_K (w : Band m j ε) (hg : BandWindow ε Λ) (stop : Stop Λ)
    (hb : Kinterval m b) (hc : unitCap a b) (hs : s.card = m)
    (hlo : bandCut m j ≤ mass s a) : moment a < G m b := by
  exact w.short_K_at hg.one hg.size stop hb hc hs hlo

theorem Band.short_F (w : Band m j ε) (hg : BandWindow ε Λ) (stop : Stop Λ)
    (ht : slope m θ t) (hθ : Finterval m θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (hw : 0 < W f) (hw' : M j ≤ √(W f)) (hs : s.card = m)
    (hlo : bandCut m j ≤ mass s (direction f)) : W f < J m θ t := by
  have ho := w.left
  have hm := M_pos w.right.pos
  have hb : bandCut m j * M j ≤ mass s (coeff f) := by
    rw [scale_mass s hw]
    exact mul_le_mul hlo hw' hm.le (show 0 ≤ mass s (direction f) by unfold mass; positivity)
  have hc' : mass s (coeff f) ≤ m*θ := by
    have aux := active_cap s hc
    rw [hs] at aux
    exact aux
  have hx0 := lt_of_lt_of_le (mul_pos w.cut_pos hm) hb
  obtain ⟨x,⟨_,he'⟩,_⟩ := invert_corr ho hx0 (hc'.trans_lt
    (mul_lt_mul_of_pos_left hθ.2 (Nat.cast_pos.mpr ho.pos)))
  have he₀ : V j ≤ W f := (pow_le_pow_left₀ hm.le hw' 2).trans_eq (sq_sqrt hw.le)
  have hxl' : max Λ large ≤ x := by
    have he₁ := w.probe_sufficient hg.one stop (le_max_right Λ large) (le_max_left Λ large)
      hg.size hg.distance hs hf (fun i => (hc i).trans hθ.2.le) he₀ hb
    exact ((corr_increasing ho).lt_iff_lt.mp (he₁.trans_eq he'.symm)).le
  have hxl : Λ ≤ x := (le_max_left _ _).trans hxl'
  have hlt : tail (coeff f) s < R m x := by
    rcases (show 0 ≤ tail (coeff f) s by unfold tail; positivity).eq_or_lt with h|h
    · rw [← h]; exact R_positive _ _
    have ha' := (probe_le s x hf).trans_lt (probe_compare hg.one stop ho hs h hxl he')
    exact lt_of_add_lt_add_right ha'
  have hsq := (sq_lt_sq₀ (show 0 ≤ tail (coeff f) s by unfold tail; positivity)
    ((show 0 ≤ tail (coeff f) s by unfold tail; positivity).trans hlt.le)).mpr hlt
  have hi := square_increment (θ := θ) ho (he'.le.trans (hc'.trans ht.2.ge))
    (fun z hz => (w.probe_small (((le_max_right _ _).trans hxl').trans hz.1)).trans hθ.1)
  rw [he', ht.2] at hi
  unfold tail at hsq
  rw [Real.sq_sqrt (by positivity)] at hsq
  unfold W normSq J
  rw [← s.sum_add_sum_compl]
  unfold mass at hi
  linarith only [hi, hsq, active_bound s hc]

end SmallCaps
