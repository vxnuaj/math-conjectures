import SmallCaps.SwitchCross

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

theorem support_strict (ho : Odd m) (h : y < z) :
    z*corr m y + R m y < z*corr m z + R m z := by
  let f := fun v => z*corr m v + R m v
  have hd (w : ℝ) : HasDerivAt f ((z-w)*speed m w) w := by
    have he := ((corr_deriv m w).const_mul z).fun_add (R_deriv m w)
    convert he using 1 <;> try rfl
    ring
  have hs : StrictMonoOn f (Set.Iic z) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
      (continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt).continuousOn
    intro v hv
    rw [interior_Iic] at hv
    rw [(hd v).deriv]
    exact mul_pos (sub_pos.mpr hv) (speed_pos ho v)
  exact hs (Set.mem_Iic.mpr h.le) Set.self_mem_Iic h

theorem cap_order (ho : Odd m) (hx : 0 < x) (hy : 0 < y)
    (hK : Kval m x = M (m+2)) (hF : Fval m y = V (m+2)) :
    beta m x * M (m+2) < level m y := by
  have hp := R_positive m y
  have hu := M_pos (show 0 < m+2 by omega)
  let z := level m y/R m y
  have hh : y < z := by
    have h1 := corr_strict ho hy
    rw [(level_slope ho hy).2] at h1
    apply (lt_div_iff₀ hp).mpr
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg m)
    linarith only [h1]
  have hz : z*R m y = level m y := div_mul_cancel₀ _ hp.ne'
  have hs : den m z * R m y = M (m+2) := by
    apply (sq_eq_sq₀ (mul_pos (den_pos _ _) hp).le hu.le).mp
    rw [mul_pow,den_sq,← show V (m+2) = M (m+2)^2 from rfl,← hF,Fval,J,← hz,mul_pow]
    ring
  have he : M (m+2) < Kval m z := by
    rw [Kval,lt_div_iff₀ (den_pos _ _)]
    apply lt_of_eq_of_lt _ (support_strict ho hh)
    rw [← hs,(level_slope ho hy).2,← hz]
    linear_combination R m y * den_sq m z
  have hxz : x < z := by
    by_contra! h
    have ht := (Kval_mono ho).monotoneOn (hy.trans hh).le hx.le h
    exact he.not_ge (ht.trans_eq hK)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (beta_mono m hxz) hu)
  rw [beta,← hs,← hz]
  have := den_pos m z
  field_simp

structure Roots (m : ℕ) (x y : ℝ) : Prop where
  odd : Odd m
  left : start < x
  right : x < √(↑(m+2:ℕ):ℝ)
  K : Kval m x = M (m+2)
  pos : 0 < y
  before : y < x
  floor : u (m+2) < level m y
  F : Fval m y = V (m+2)

theorem roots (ho : Odd m) : ∃ x y, Roots m x y := by
  obtain ⟨x,hx,hK⟩ := K_tie ho
  obtain ⟨y,hy,hθ,hF⟩ := F_tie ho (start_pos.trans hx.1) hK
  exact ⟨x,y,ho,hx.1,hx.2,hK,hy.1,hy.2,hθ,hF⟩

theorem Roots.positive (h : Roots m x y) : 0 < x := h.pos.trans h.before

theorem Roots.unique (h : Roots m x y) (h' : Roots m a b) : a = x ∧ b = y :=
  ⟨(Kval_mono h.odd).injOn h'.positive.le h.positive.le (h'.K.trans h.K.symm),
    (Fval_mono h.odd).injOn h'.pos.le h.pos.le (h'.F.trans h.F.symm)⟩

theorem Roots.K_location (h : Roots m x y) :
    beta m x ∈ Set.Ioo (1/√(↑(m+2:ℕ):ℝ)) (1/√(m:ℝ)) ∧ G m (beta m x) = M (m+2) := by
  exact ⟨⟨(beta_start m).symm.trans_lt (beta_mono m h.left),beta_high h.odd h.positive⟩,
    (G_beta m h.positive).trans h.K⟩

theorem Roots.F_location (h : Roots m x y) :
    level m y ∈ Set.Ioo (u (m+2)) (u m) ∧ slope m (level m y) y ∧
      J m (level m y) y = V (m+2) :=
  ⟨⟨h.floor,level_high h.odd _⟩,level_slope h.odd h.pos,h.F⟩


def sameOrder (p q x y : ℝ) : Prop :=
  (p < q ↔ x < y) ∧ (p = q ↔ x = y) ∧ (q < p ↔ y < x)

theorem Roots.K_order (h : Roots m x y) (hb : 0 < b) (hu : b < 1/√(m:ℝ)) :
    sameOrder (G m b) (M (m+2)) b (beta m x) := by
  have h1 : b ∈ Set.Ioo 0 (1/√(m:ℝ)) := ⟨hb,hu⟩
  have h2 : beta m x ∈ Set.Ioo 0 (1/√(m:ℝ)) :=
    ⟨beta_pos _ h.positive,h.K_location.1.2⟩
  rw [← h.K_location.2]
  have hm := G_strict h.odd
  exact ⟨hm.lt_iff_lt h1 h2,hm.eq_iff_eq h1 h2,hm.lt_iff_lt h2 h1⟩

theorem Roots.F_order (h : Roots m x y) (ht : slope m θ t) :
    sameOrder (J m θ t) (V (m+2)) θ (level m y) := by
  rw [← slope_level h.odd ht,← h.F]
  have hm := Fval_mono h.odd
  have hl := level_mono h.odd
  exact ⟨(hm.lt_iff_lt ht.1.le h.pos.le).trans hl.lt_iff_lt.symm,
    (hm.eq_iff_eq ht.1.le h.pos.le).trans hl.injective.eq_iff.symm,
    (hm.lt_iff_lt h.pos.le ht.1.le).trans hl.lt_iff_lt.symm⟩

/-- Both scalar switches exist and are unique at every odd width,
regardless of whether the optimization formula has been proved there. -/
theorem all_switches (ho : Odd m) :
    ∃ x y, Roots m x y ∧ beta m x * M (m+2) < level m y ∧
      (∀ b, 0 < b → b < 1/√(m:ℝ) → sameOrder (G m b) (M (m+2)) b (beta m x)) ∧
      (∀ θ t, slope m θ t → sameOrder (J m θ t) (V (m+2)) θ (level m y)) := by
  obtain ⟨x,y,h⟩ := roots ho
  exact ⟨x,y,h,cap_order ho h.positive h.pos h.K h.F,
    fun _ => h.K_order,fun _ _ => h.F_order⟩

end SmallCaps.Switch

