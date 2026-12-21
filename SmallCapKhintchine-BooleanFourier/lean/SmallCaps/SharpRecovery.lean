import SmallCaps.EntropyModulus

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

/-- A uniform estimate at any scale y up to reciprocal normalized deficit.
No division by the deficit is required, even on the plateau. -/
theorem vote_modulus (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) (h : ℝ),
      0 < W f → Near (direction f) s h → bounded f →
      (V s.card-W f)*y ≤ u s.card^2 →
      u s.card * voteCost f s (direction f) ≤
        (1/2+(1/4+ε)*(log y/y))*(V s.card-W f) := by
  filter_upwards [entropy_modulus he,eventually_ge_atTop (1:ℝ)]
    with y H hy n f s h hw hn hf hs
  let U := u s.card
  let A := voteCost f s (direction f)
  let z := V s.card-W f
  have hu : 0 < U := u_pos hn.odd.pos
  have h₁ : 2*U*A ≤ 3*z := hn.voteCost_bound hw hf
  have ha : 0 ≤ A := voteCost_nonneg _ _ _
  have hz : 0 ≤ z := by linarith only [h₁,mul_nonneg hu.le ha]
  have hp : 0 < y := zero_lt_one.trans_le hy
  change z*y ≤ U^2 at hs
  change U*A ≤ _*z
  rcases ha.eq_or_lt with hh|hh
  · rw [← hh,mul_zero]
    have := log_nonneg hy
    positivity
  have hb : A ≤ 2*U := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [h₁,hs,le_mul_of_one_le_right hz hy,sq_nonneg U]
  have hl : 2*U*A-2*A^2*log (16000*U/A) ≤ z := vote_entropy hn.odd hf hh hb
  have h₂ : 2*(A/U)-2*(A/U)^2*log (16000/(A/U)) ≤ z/U^2 := by
    rw [div_div_eq_mul_div]
    field_simp
    rw [mul_comm 16000 U] at hl
    linarith only [hl]
  have hx := H (A/U) (z/U^2) (by positivity) (by positivity)
    (by rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]; exact hs)
    (by field_simp; linarith only [h₁,hz]) h₂
  field_simp at hx ⊢
  linarith only [hx]

theorem sharp_width_F (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Odd m → ∀ {θ t : ℝ}, Finterval m θ → slope m θ t →
    ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
      max (V (m+4)) (J m θ t) < W f →
      ∃ g : Cube n → ℝ, majority (m+2) g ∧
        u (m+2) * E (fun x => |f x-g x|) ≤
          (1/2+(1/4+ε)*(log (m+2:ℝ)/(m+2:ℝ)))*(V (m+2)-W f) := by
  have hl : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (vote_modulus he),eventually_ge_atTop 56000]
    with m H hm ho θ t hb ht n f hf hc hp
  have d : WidthData m (m+4) (1/14000) (263/60) :=
    explicit_band (r:=1) ho (by norm_num; exact hm)
  obtain ⟨hw,s,h,hs,hn⟩ := d.whole_F hb ht hf hc hp
  have hx : (V s.card-W f)*((m:ℝ)+2) ≤ u s.card^2 := by
    have h₂ : V (s.card+2) < W f := by rw [hs]; exact (max_lt_iff.mp hp).1
    rw [show (m:ℝ)+2=(s.card:ℝ) by rw [hs]; push_cast; rfl,mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂.le _)
      (by positivity)).trans (V_next_bound hn.odd).le
  refine ⟨fun x => sg (block s (direction f) x),by
    simpa only [hs] using block_majority s (direction f) hn.odd,?_⟩
  have hh := (mul_le_mul_of_nonneg_left (voteCost_l1 hn.odd f (direction f))
    (u_pos hn.odd.pos).le).trans (H f s h hw hn hf hx)
  simpa only [hs] using hh

end SmallCaps

