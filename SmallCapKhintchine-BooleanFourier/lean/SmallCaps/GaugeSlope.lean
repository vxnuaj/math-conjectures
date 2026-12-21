import SmallCaps.RowGauge

noncomputable section
namespace SmallCaps.RowSharp
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open MeasureTheory
variable {p q e c L α β η ζ : ℝ} {w : Vec n} {l : ℕ} {xₙ : ι → ℝ}

open Switch

theorem Gauge.pos (G : Gauge k c v t p z) : 0 < t := by
  have hv := G.rad
  by_contra! h
  have h₁ : √(k:ℝ)*(v*t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (sqrt_nonneg _) (mul_nonpos_of_nonneg_of_nonpos hv.le h)
  linarith only [G.cos,G.slope,h₁]

theorem Gauge.upper (G : Gauge k c v t p z) : c < 1 := by
  by_contra! h
  linarith only [G.circle,one_le_pow₀ h (n:=2),sq_pos_of_pos G.rad]

theorem Gauge.radius (G : Gauge k c v t p z) : v^2*((k:ℝ)+1)^2 ≤ 4 := by
  have hp := M_pos G.odd.pos
  have hq := M_pos (show 0 < k+2 by omega)
  have h : M k^2*(1-c)*((k:ℝ)+1)^2 ≤ 2*M k^2 := by
    have h₁ : M k*(1-c) ≤ 2*(M k-M (k+2)) := by linarith only [G.near,G.outside]
    have hh := V_step G.odd
    unfold V at hh
    linarith only [hh,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp.le)
      (sq_nonneg ((k:ℝ)+1)),mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (M_step G.odd).le hq.le) (sq_nonneg ((k:ℝ)+1))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have h₁ : v^2 ≤ 2*(1-c) := by linarith only [G.circle,sq_nonneg (1-c)]
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ M k^2*((k:ℝ)+1)^2)]

theorem Gauge.angle (G : Gauge k c v t p z) : c^2=(k:ℝ)*v^2*t^2 := by
  rw [G.slope,mul_pow,sq_sqrt (by positivity),mul_pow,mul_assoc]

theorem Gauge.coarse (G : Gauge k c v t p z) : (k:ℝ) ≤ 16*t^2 := by
  have h₁ : (k:ℝ)^2*v^2 ≤ 4 := by
    linarith only [G.radius,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg v),sq_nonneg v]
  have h₂ : 1/4 ≤ c^2 := by linarith only [pow_le_pow_left₀ (by norm_num) G.cos 2]
  rw [G.angle] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]

theorem Gauge.budget (G : Gauge k c v t p z) :
    (v^2*((k:ℝ)+1)^2-1) ≤ 8*p*((k:ℝ)+1) := by
  have hv := G.rad
  have hp := M_pos G.odd.pos
  have hq := M_pos (show 0 < k+2 by omega)
  have hc : 0 < c := by linarith only [G.cos]
  have hh : M (k+2)^2-(M k*c)^2 ≤ 2*M k*(v*p) := by
    have h₁ : M (k+2)-M k*c ≤ v*p := by linarith only [G.value,G.outside]
    have h₂ : M (k+2)+M k*c ≤ 2*M k := by
      linarith only [M_step G.odd,mul_le_of_le_one_right hp.le G.upper.le]
    linarith only [mul_le_mul h₁ h₂ (by positivity) (mul_nonneg hv.le G.excess)]
  have h₃ := V_step G.odd
  unfold V at h₃
  have h₄ : M k*(v^2*((k:ℝ)+1)^2-1) ≤ 2*(v*p)*((k:ℝ)+1)^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((k:ℝ)+1)),h₃,
      congrArg (fun z => z*M k^2*((k:ℝ)+1)^2) G.circle]
  have h₅ : v*((k:ℝ)+1) ≤ 2 := le_of_sq_le_sq (by
    rw [mul_pow]; linarith only [G.radius]) (by norm_num)
  have h₆ : 2*(v*p)*((k:ℝ)+1)^2 ≤ 4*p*((k:ℝ)+1) := by
    have := G.excess
    linarith only [mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ p*((k:ℝ)+1))]
  apply le_of_mul_le_mul_left _ hp
  have := G.excess
  linarith only [h₄,h₆,mul_le_mul_of_nonneg_right (M_half G.odd).le
    (by positivity : 0 ≤ p*((k:ℝ)+1))]

theorem Gauge.floor (G : Gauge k c v t p z) :
    (k:ℝ)+2-t^2 ≤ 64*k^2*p := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast G.odd.pos
  have hp := G.excess
  by_cases h : t^2 ≤ (k:ℝ)+2
  · have h₁ : 1 ≤ v^2*((k:ℝ)+1)^2 := by
      linarith only [G.angle,G.circle,mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ (k:ℝ)*v^2)]
    have h₂ : (k:ℝ)+2-t^2 ≤ ((k:ℝ)+2-t^2)*(v^2*((k:ℝ)+1)^2) :=
      le_mul_of_one_le_right (sub_nonneg.mpr h) h₁
    have h₃ : ((k:ℝ)+1)^3 ≤ 8*k^3 := by
      linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1)
        (by linarith only [hk] : (k:ℝ)+1 ≤ 2*k) 3]
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hk)
    have he : (k:ℝ)*v^2*((k:ℝ)+2-t^2) = v^2*((k:ℝ)+1)^2-1 := by
      linarith only [G.angle,G.circle]
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right (he.trans_le G.budget) (sq_nonneg ((k:ℝ)+1)),
      mul_le_mul_of_nonneg_right h₃ hp]
  exact (sub_nonpos.mpr (le_of_not_ge h)).trans (by positivity)

end SmallCaps.RowSharp

