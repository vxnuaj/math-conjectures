import SmallCaps.SliceScale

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

def coarse (k : ℕ) := 1/2+log k/(k:ℝ)
def price (k : ℕ) (t : ℝ) := (k:ℝ)*toll k t/u k
def charge (k : ℕ) (t : ℝ) := t^2*coarse k + 2*t*price k t + 4*price k t^2

theorem charge_pos (hk : 0 < k) (ht : 0 < t) : 0 < charge k t := by
  have := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have := toll_pos k t
  have := u_pos hk
  unfold charge coarse price
  positivity

theorem small_error (hk : 0 < k) (ht : log 16000 + log k + 4 ≤ t^2)
    (ha : 0 < a) (hb : 0 < b) (hm : (k:ℝ)*a/b ≤ 1/4)
    (hq : q ≤ 2*a^2*log (16000*b/a)) : k*q ≤ t^2/2*b*a := by
  have hr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ log 16000 + log k := add_nonneg (log_nonneg (by norm_num)) (log_nonneg hr)
  have hh := mul_le_mul_of_nonneg_left (entropy_log (div_pos ha hb) hr)
    (Nat.cast_nonneg (α:=ℝ) k)
  rw [div_div_eq_mul_div,mul_add,mul_one_div,div_self (by positivity : (k:ℝ)≠0)] at hh
  have h : 2*(k:ℝ)*(a/b)*log (16000*b/a) ≤ t^2/2 := by
    rw [mul_div_assoc] at hm
    linarith only [ht,hh,mul_le_mul_of_nonneg_right hm hl]
  apply (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg k)).trans
  field_simp at h
  rw [mul_comm b 16000] at h
  linarith only [mul_le_mul_of_nonneg_right h ha.le]

theorem large_error (_ht : 0 < t) (ha : 0 < a) (hl : 1/4 ≤ (k:ℝ)*a/u k)
    (hu : (k:ℝ)*a/u k ≤ coarse k) (hk : 0 < k)
    (hq : q ≤ (t*a+toll k t)^2) : k*q ≤ charge k t*u k*a := by
  have hp := u_pos hk
  have h₁ := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*price k t^2 by positivity)
  have h : (t*((k:ℝ)*a/u k)+price k t)^2 ≤ charge k t*((k:ℝ)*a/u k) := by
    unfold charge
    linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (k:ℝ)*a/u k),h₂]
  unfold charge price at h
  apply (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg k)).trans
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  unfold charge price
  field_simp at h ⊢
  linarith only [h]

variable {X Y : ι → ℝ}

theorem price_scale (H : Track F N X Y) :
    Tendsto (fun i => Y i * price (N i) (Y i)) F (𝓝 (1/2)) := by
  apply (toll_scale H).congr'
  filter_upwards with i
  unfold price
  ring

theorem charge_scale (H : Track F N X Y) :
    Tendsto (fun i => charge (N i) (Y i)-Y i^2/2) F (𝓝 1) := by
  have h := (price_scale H).div_atTop H.y_infty
  have hp : Tendsto (fun i => price (N i) (Y i)) F (𝓝 0) := by
    apply h.congr'
    filter_upwards [H.roots] with i hi
    rw [mul_div_cancel_left₀ _ hi.pos.ne']
  have he := ((log_error H).add ((price_scale H).const_mul 2)).add ((hp.pow 2).const_mul 4)
  norm_num at he
  exact he.congr' (Eventually.of_forall fun i => by unfold charge coarse; ring)

theorem charge_exact (H : Track F N X Y) :
    Tendsto (fun i => 4*coarse (N i)*charge (N i) (Y i) - Y i^2) F (𝓝 2) := by
  have hc : Tendsto (fun i => coarse (N i)) F (𝓝 (1/2)) := by
    have h : Tendsto (fun y : ℝ => log y/y) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa only [add_zero,coarse,Function.comp_def] using (h.comp H.grow).const_add (1/2)
  have h := (((hc.mul (charge_scale H)).const_mul 4).add ((log_error H).const_mul 2))
  norm_num at h
  exact h.congr' (Eventually.of_forall fun i => by unfold coarse; ring)

end SmallCaps.Slice

