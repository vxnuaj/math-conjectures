import SmallCaps.SliceEntropy

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

/-! Invert the entropy estimate twice. The scale y may be as large as the
reciprocal normalized deficit. The first pass only needs a coarse slope. -/

theorem entropy_log (ha : 0 < a) (hy : 1 ≤ y) :
    a*log (16000/a) ≤ a*(log 16000+log y)+1/y := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have he : log (16000/a) = log 16000+log y+log (1/(y*a)) := by
    rw [log_div (by norm_num) ha.ne',log_div one_ne_zero (by positivity),log_one,
      log_mul hp.ne' ha.ne']
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by positivity : 0 < 1/(y*a))) ha.le
  rw [mul_sub,show a*(1/(y*a))=1/y by field_simp] at h
  linarith only [h,ha]

def entropyStep (b y : ℝ) := 1/2 + b*(b*(log 16000+log y)+1)/y

theorem entropy_step (ha : 0 < a) (hy : 1 ≤ y) (_hz : 0 ≤ z) (hb : 0 ≤ b)
    (hs : z*y ≤ 1) (hd : a ≤ b*z) (hl : 2*a - 2*a^2*log (16000/a) ≤ z) :
    a ≤ entropyStep b y * z := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have h₁ : a ≤ b/y := by
    rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hd hp.le).trans (by
      rw [mul_assoc]; exact mul_le_of_le_one_right hb hs)
  have h₂ : 0 ≤ log 16000+log y := add_nonneg (log_nonneg (by norm_num)) (log_nonneg hy)
  have h₃ : a*log (16000/a) ≤ (b*(log 16000+log y)+1)/y := by
    apply (entropy_log ha hy).trans
    rw [add_div,mul_div_right_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right h₁ h₂) _
  have h₄ := (mul_le_mul_of_nonneg_left h₃ ha.le).trans
    (mul_le_mul_of_nonneg_right hd (by positivity))
  unfold entropyStep
  rw [mul_div_assoc]
  linarith only [h₄,hl]

def entropyFirst (y : ℝ) := entropyStep 2 y

theorem entropy_first_limit : Tendsto entropyFirst atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₁ := (tendsto_const_nhds (x:=log 16000)).div_atTop (tendsto_id (α:=ℝ))
  have h₂ := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop (tendsto_id (α:=ℝ))
  have he := ((((h₁.add h).const_mul 4).add h₂).const_add (1/2))
  norm_num only [add_zero,mul_zero] at he
  exact he.congr' (Eventually.of_forall fun y => by simp only [entropyFirst,entropyStep,id]; ring)

theorem entropy_second_limit :
    Tendsto (fun y : ℝ => entropyFirst y *
      (entropyFirst y * ((log 16000+log y)/log y)+1/log y)) atTop (𝓝 (1/4)) := by
  have h := entropy_first_limit
  have h₁ := (tendsto_const_nhds (x:=log 16000)).div_atTop tendsto_log_atTop
  have h₂ := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_log_atTop
  have he := h.mul ((h.mul (h₁.add_const 1)).add h₂)
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  simp only [add_div,div_self (log_pos hy).ne',one_div]

theorem entropy_modulus (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ a z : ℝ, 0 < a → 0 ≤ z → z*y ≤ 1 → a ≤ 2*z →
      2*a-2*a^2*log (16000/a) ≤ z →
      a ≤ (1/2+(1/4+ε)*(log y/y))*z := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    entropy_second_limit.eventually (gt_mem_nhds (lt_add_of_pos_right (1/4) he)),
    entropy_first_limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with y hy hh hb a z ha hz hs hd hl
  have h₁ := entropy_step ha hy.le hz (by norm_num : (0:ℝ) ≤ 2) hs hd hl
  have h₂ := entropy_step ha hy.le hz hb.le hs h₁ hl
  apply h₂.trans (mul_le_mul_of_nonneg_right _ hz)
  unfold entropyStep
  apply add_le_add_right
  have hr := log_pos hy
  have ht : 0 < y := zero_lt_one.trans hy
  have h := mul_le_mul_of_nonneg_right hh.le (show 0 ≤ log y/y by positivity)
  field_simp at h ⊢
  linarith only [h]

end SmallCaps

