import SmallCaps.SwitchCaps

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def start := (1:ℝ) / √2

theorem start_pos : 0 < start := by unfold start; positivity
theorem start_sq : 2*start^2 = 1 := by
  rw [start,div_pow,sq_sqrt (by norm_num)]
  norm_num

theorem start_scale (m : ℕ) : den m start = start*√(↑(m+2:ℕ):ℝ) := by
  have := start_pos
  apply (sq_eq_sq₀ (den_pos _ _).le (by positivity)).mp
  rw [den_sq,mul_pow,sq_sqrt (by positivity)]
  push_cast
  linarith only [start_sq]

theorem beta_start (m : ℕ) : beta m start = 1/√(↑(m+2:ℕ):ℝ) := by
  have := start_pos
  rw [beta,start_scale]
  field_simp

theorem K_start (ho : Odd m) : Kval m start < M (m+2) := by
  have h := gain_bound ho start_pos
  have hp := start_pos
  rw [Kval,div_lt_iff₀ (den_pos _ _),M,start_scale]
  have hd : √(↑(m+2:ℕ):ℝ) * u (m+2) * (start * √(↑(m+2:ℕ):ℝ)) =
      start * ((m:ℝ)+2) * u (m+2) := by
    rw [show (m:ℝ)+2 = ↑(m+2:ℕ) by push_cast; rfl]
    linear_combination start*u (m+2)*(sq_sqrt (show 0 ≤ (↑(m+2:ℕ):ℝ) by positivity))
  rw [hd]
  have he : gain m start < start*u (m+2) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*start)
    exact h.trans_eq (by linear_combination -u (m+2)*start_sq)
  unfold gain at he
  linarith only [he,congrArg (fun z => start*z) (u_step ho)]

theorem end_scale (m : ℕ) : den m (√(↑(m+2:ℕ):ℝ)) = (m:ℝ)+1 := by
  apply (sq_eq_sq₀ (den_pos _ _).le (by positivity)).mp
  rw [den_sq,sq_sqrt (by positivity)]
  push_cast
  ring

theorem K_end (ho : Odd m) : M (m+2) < Kval m (√(↑(m+2:ℕ):ℝ)) := by
  have he := gain_pos ho (sqrt_nonneg (↑(m+2:ℕ):ℝ))
  rw [M,Kval,end_scale,lt_div_iff₀ (by positivity)]
  unfold gain at he
  linarith only [he,congrArg (fun z => √(↑(m+2:ℕ):ℝ)*z) (u_step ho)]

theorem F_start (ho : Odd m) (hs : slope m (u (m+2)) t) : Fval m t < V (m+2) := by
  rw [Fval,slope_level ho hs,J,V_formula]
  have he : loss m t = u (m+2) := by
    rw [loss,hs.2]
    linarith only [u_step ho]
  have hh := response_bound ho t
  rw [he] at hh
  push_cast
  linarith only [hh]

theorem cross_id (ho : Odd m) (t : ℝ) :
    m*(den m t)^2*(Fval m t-(Kval m t)^2) = (corr m t-m*t*R m t)^2 := by
  have hp := den_pos m t
  have hu : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
  rw [Fval_eq ho,Kval]
  field_simp
  rw [den_sq]
  ring

theorem cross_strict (ho : Odd m) (ht : 0 < t) : Kval m t^2 < Fval m t := by
  have hh := sq_pos_of_pos (sub_pos.mpr (corr_strict ho ht))
  rw [← cross_id ho] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (by positivity))

theorem K_tie (ho : Odd m) :
    ∃ x ∈ Set.Ioo start (√(↑(m+2:ℕ):ℝ)), Kval m x = M (m+2) := by
  have h : start < √(↑(m+2:ℕ):ℝ) := by
    apply (sq_lt_sq₀ start_pos.le (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    push_cast
    linarith only [start_sq,Nat.cast_nonneg m (α := ℝ)]
  have hc : Continuous (Kval m) := continuous_iff_continuousAt.mpr fun x =>
    (Kval_deriv m x).continuousAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h.le hc.continuousOn
    (show M (m+2) ∈ Set.Icc _ _ from ⟨(K_start ho).le,(K_end ho).le⟩)
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (fun h => (K_start ho).ne (h ▸ he)),
    lt_of_le_of_ne hx.2 (fun h => (K_end ho).ne (h ▸ he.symm))⟩,he⟩

theorem F_tie (ho : Odd m) (hx : 0 < x) (he : Kval m x = M (m+2)) :
    ∃ y ∈ Set.Ioo (0:ℝ) x, u (m+2) < level m y ∧ Fval m y = V (m+2) := by
  have hu := u_pos (show 0 < m+2 by omega)
  have hl : u (m+2) < u m := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ho.pos
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [u_step ho,hu]
  obtain ⟨t,hs,_⟩ := solve_slope ho hu hl
  have hh := F_start ho hs
  have ht : V (m+2) < Fval m x := by rw [V,← he]; exact cross_strict ho hx
  have hd : t ≤ x := le_of_not_gt fun h =>
    (hh.trans ht).not_ge (Fval_mono ho hx.le hs.1.le h).le
  have hc : Continuous (Fval m) := continuous_iff_continuousAt.mpr fun z =>
    (Fval_deriv ho z).continuousAt
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hd hc.continuousOn
    (show V (m+2) ∈ Set.Icc _ _ from ⟨hh.le,ht.le⟩)
  have hty := lt_of_le_of_ne hy.1 (fun h => hh.ne (h ▸ hy'))
  refine ⟨y,⟨hs.1.trans hty,lt_of_le_of_ne hy.2 (fun h => ht.ne (h ▸ hy'.symm))⟩,?_,hy'⟩
  rw [← slope_level ho hs]
  exact level_mono ho hty

end SmallCaps.Switch

