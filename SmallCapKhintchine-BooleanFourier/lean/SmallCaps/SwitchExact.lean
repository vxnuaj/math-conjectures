import SmallCaps.SwitchApproach

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {ι : Type*} {f : Filter ι} {m : ι → ℕ} {x y t : ι → ℝ}

theorem margin_exact {k : ℕ} {a b : ℝ} (h : Roots k a b) :
    u (k+2)*((↑(k+2:ℕ):ℝ)-a^2) =
    gain k a * (√(↑(k+2:ℕ):ℝ)*den k a + a*((k:ℝ)+1)) := by
  have hh := h.K
  rw [Kval,div_eq_iff (den_pos _ _).ne'] at hh
  have he : gain k a = M (k+2)*den k a - a*(k*u k) := by
    unfold gain
    linarith only [hh]
  apply mul_left_cancel₀ (u_pos (show 0 < k+2 by omega)).ne'
  rw [he,mul_comm _ (_+_),← mul_assoc _ (_+_),
    show u (k+2)*(√(↑(k+2:ℕ):ℝ)*den k a + a*((k:ℝ)+1)) =
      M (k+2)*den k a + a*(k*u k) by
      unfold M
      linarith only [congrArg (a*·) (u_step h.odd)],
    ← sq_sub_sq, K_margin h.odd]
  ring

theorem Track.ratio (h : Track f m x y) :
    Tendsto (fun i => x i/√(↑(m i+2:ℕ):ℝ)) f (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).div h.count.sqrt (by norm_num)
  rw [sqrt_one,div_one] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  simp only [Pi.div_apply,sqrt_div (by positivity : (0:ℝ) ≤ ↑(m i+2:ℕ)),sqrt_sq hi.positive.le]
  rw [one_div,inv_div]

theorem Track.K_exact (h : Track f m x y) :
    Tendsto (fun i => ((↑(m i+2:ℕ):ℝ)-(x i)^2) /
      (8*√(↑(m i+2:ℕ):ℝ)*φ (√(↑(m i+2:ℕ):ℝ)))) f (𝓝 1) := by
  have he := (((premium_scale h.odd h.x_infty).mul h.phi_ratio).mul
    (h.den_scale.add (h.normalize.mul h.ratio))).div_const 2
  rw [one_mul,one_mul,show ((1:ℝ)+1)/2 = 1 by norm_num] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have := hi.positive
  have := u_pos (show 0 < m i + 2 by omega)
  have := φ_pos (x i)
  have := φ_pos (√(↑(m i+2:ℕ):ℝ))
  unfold density
  field_simp
  linarith only [margin_exact hi]


theorem Track.K_correction (h : Track f m x y) :
    Tendsto (fun i => (1-m i*(beta (m i) (x i))^2-aStar (m i)) /
      (8*m i*√(↑(m i+2:ℕ):ℝ)*φ (√(↑(m i+2:ℕ):ℝ))/((m i:ℝ)+1)^4))
      f (𝓝 1) := by
  have he := h.K_exact.mul ((h.normalize.div h.den_scale one_ne_zero).pow 2)
  rw [div_one,one_pow,one_mul] at he
  apply he.congr'
  filter_upwards [h.roots] with i hi
  have h0 := hi.odd.pos
  have h1 := hi.positive
  have h2 := den_pos (m i) (x i)
  have h3 := φ_pos (√(↑(m i+2:ℕ):ℝ))
  simp only [Pi.div_apply,beta_noise,aStar]
  field_simp
  rw [den_sq]
  push_cast
  ring

end SmallCaps.Switch

