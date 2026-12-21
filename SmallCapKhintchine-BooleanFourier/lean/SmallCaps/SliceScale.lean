import SmallCaps.SliceDual

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

open Switch

theorem contract_limit : Tendsto contraction atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_pow_atTop (by decide : 4≠0))).const_sub 1
  rw [sub_zero] at h
  exact h

theorem density_shift :
    Tendsto (fun t => φ (contraction t*(contraction t*t))/φ t) atTop (𝓝 1) := by
  have h := (((contract_limit.pow 2).const_add 1).mul
    (contract_limit.const_add 1)).div_atTop (tendsto_pow_atTop (by decide : 2≠0))
  have he := h.rexp
  rw [exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [φ,div_div_div_cancel_right₀ (by positivity : √(2*π)≠0),← exp_sub]
  congr 1
  have h₁ : (1-contraction t)*t^4 = 2 := by
    rw [contraction,sub_sub_cancel,div_mul_cancel₀ _ (by positivity)]
  field_simp
  linear_combination (norm:=ring) -((1+contraction t^2)*(1+contraction t))*h₁

variable {X Y : ι → ℝ}

theorem power_scale (H : Track F N X Y) (j : ℕ) :
    Tendsto (fun i => (Y i)^(2*j)/(N i:ℝ)) F (𝓝 0) := by
  have h := ((((phi_decay j).comp H.y_infty).div_atTop H.y_infty).const_mul 8).div
    H.gaussian one_ne_zero
  norm_num at h
  apply h.congr'
  filter_upwards [H.roots] with i hi
  have := hi.pos
  have := hi.odd.pos
  have := φ_pos (Y i)
  simp only [Pi.div_apply]
  field_simp

theorem log_error (H : Track F N X Y) :
    Tendsto (fun i => (Y i)^2*(log (N i)/(N i:ℝ))) F (𝓝 0) := by
  have h := ((H.log_scale.mul (power_scale H 2)).div_const 2)
  norm_num at h
  apply h.congr'
  filter_upwards [H.roots] with i hi
  have := hi.pos
  have := hi.odd.pos
  field_simp

theorem spill_negligible (H : Track F N X Y) :
    Tendsto (fun i => N i * Y i * (2*exp (-4*Y i^2)) / u (N i)) F (𝓝 0) := by
  have h := ((power_scale H 1).const_mul 4)
  norm_num at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [H.roots] with i hi
    have := hi.pos
    have := u_pos hi.odd.pos
    positivity
  filter_upwards [H.roots,H.log_scale.eventually_lt_const (by norm_num : (1:ℝ)<4/3),
    H.y_infty.eventually (eventually_ge_atTop 1)] with i hi hl hp
  have hu := u_pos hi.odd.pos
  have hy := hi.pos
  have hk := hi.odd.pos
  have hm : (1:ℝ) ≤ N i := by exact_mod_cast hk
  have h₁ : (1:ℝ)/2 ≤ N i*u (N i) := (M_half hi.odd).le.trans
    (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) hu.le)
  have hx : 1/2 ≤ (N i:ℝ)^4*u (N i) :=
    h₁.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide)) hu.le)
  apply le_trans (b:=N i*Y i*(2*(1/(N i:ℝ)^6))/u (N i))
  · gcongr
    exact switch_mesh_bound hk hy hl.le
  field_simp
  linarith only [hx,le_mul_of_one_le_left (by positivity : 0 ≤ (N i:ℝ)^4*u (N i)) hp]

theorem toll_scale (H : Track F N X Y) :
    Tendsto (fun i => N i * Y i * toll (N i) (Y i) / u (N i)) F (𝓝 (1/2)) := by
  have h := ((((H.gaussian.mul H.step).mul (density_shift.comp H.y_infty)).div
    ((contract_limit.comp H.y_infty).pow 6) (by norm_num)).div_const 2).add
      (spill_negligible H)
  norm_num at h
  apply h.congr'
  filter_upwards [H.roots,H.y_infty.eventually (eventually_ge_atTop 8)] with i hi ht
  have := hi.odd.pos
  have := hi.pos
  have := φ_pos (Y i)
  have := u_pos hi.odd.pos
  have := (by norm_num : (0:ℝ)<3/4).trans_le (contraction_pos ht)
  simp only [toll]
  have h₁ : u (N i+2) = u (N i) * (N i:ℝ)/(N i+1) :=
    (eq_div_iff (by positivity)).mpr (u_step hi.odd)
  rw [h₁]
  field_simp
  ring

end SmallCaps.Slice

