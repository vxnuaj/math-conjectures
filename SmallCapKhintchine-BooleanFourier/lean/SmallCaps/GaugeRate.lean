import SmallCaps.GaugeSlope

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

def base (k : ℕ) := √(↑(k+2:ℕ):ℝ)
def rate (k : ℕ) := φ (base k)/base k
def slack (k : ℕ) := 384*(k:ℝ)^2*exp (-(1/32:ℝ)*k)
def factorK (k : ℕ) (η : ℝ) :=
  8*(1+η)*(1+8/((k:ℝ)+1)^2)*(1+slack k)*exp (slack k/2)
def rowRate (k : ℕ) (ε : ℝ) := 2+(16+ε)*rate k

theorem base_pos (k : ℕ) : 0 < base k := by unfold base; positivity
theorem base_sq (k : ℕ) : base k^2 = (k:ℝ)+2 := by
  rw [base,sq_sqrt (by positivity)]; push_cast;rfl

theorem rate_pos (k : ℕ) : 0 < rate k := div_pos (φ_pos _) (base_pos _)
theorem slack_nn (k : ℕ) : 0 ≤ slack k := by unfold slack; positivity

theorem base_top : Tendsto base atTop atTop := by
  have h : Tendsto (fun k : ℕ => k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ k+2 by omega) tendsto_id
  exact tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

theorem rate_zero : Tendsto rate atTop (𝓝 0) := (phi_limit.comp base_top).div_atTop base_top

theorem slack_zero : Tendsto slack atTop (𝓝 0) := by
  have h := ((decay_rate (by norm_num : (0:ℝ)<1/32) 2).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 384
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by simp [slack,mul_assoc])

theorem rate_margin (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, rowRate k ε*factorK k (ε/64) ≤ 16+ε := by
  have h₁ := tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ := (tendsto_const_nhds (x:=(8:ℝ))).div_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp h₁)
  have hh := ((rate_zero.const_mul (16+ε)).const_add 2).mul
    ((((h₂.const_add 1).const_mul (8*(1+ε/64))).mul
      (slack_zero.const_add 1)).mul (slack_zero.div_const 2).rexp)
  simp only [mul_zero,zero_div,add_zero,exp_zero,mul_one] at hh
  exact (hh.eventually_lt_const (show 2*(8*(1+ε/64)) < 16+ε by linarith only [he])).mono
    (fun _ h => h.le)

theorem Gauge.close (G : Gauge k c v t p z) (hp : p ≤ 6*exp (-(t^2/2))) :
    base k^2-t^2 ≤ slack k := by
  rw [base_sq]
  have h : exp (-(t^2/2)) ≤ exp (-(1/32:ℝ)*k) :=
    exp_le_exp.mpr (by linarith only [G.coarse])
  apply G.floor.trans
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_left h (sq_nonneg (k:ℝ))]

theorem Gauge.price (G : Gauge k c v t p z) (ht : 1 ≤ t) (hp : p ≤ 6*exp (-(t^2/2))) :
    φ t/(c*t) ≤ (1+8/((k:ℝ)+1)^2)*(1+slack k)*exp (slack k/2)*rate k := by
  have hc : 0 < c := by linarith only [G.cos]
  have h₀ := G.close hp
  have h₁ : φ t ≤ exp (slack k/2)*φ (base k) := by
    rw [φ,φ,← mul_div_assoc,← exp_add]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [exp_le_exp]
    linarith only [h₀]
  have hs := slack_nn k
  have h₂ : base k ≤ (1+slack k)*t := by
    by_cases h : base k ≤ t
    · exact h.trans (le_mul_of_one_le_left G.pos.le (by linarith))
    have h' : base k - t ≤ base k^2-t^2 := by
      linarith only [le_mul_of_one_le_right (sub_nonneg.mpr (le_of_not_ge h))
        (show 1 ≤ base k+t by linarith only [ht,h])]
    linarith only [h',h₀,le_mul_of_one_le_right hs ht]
  have h₃ : 1 ≤ (1+8/((k:ℝ)+1)^2)*c := by
    have hh := G.upper
    have hx : (1-c)*((k:ℝ)+1)^2 ≤ 4 := by
      have he : 1-c ≤ v^2 := by linarith only [G.circle,mul_le_of_le_one_right hc.le hh.le]
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans G.radius
    field_simp
    linarith only [hx,G.cos]
  have h₄ : base k ≤ (1+8/((k:ℝ)+1)^2)*c*((1+slack k)*t) :=
    h₂.trans (le_mul_of_one_le_left (by positivity : 0 ≤ (1+slack k)*t) h₃)
  have hb := base_pos k
  have ht' := G.pos
  rw [rate,← mul_div_assoc,div_le_div_iff₀ (by positivity) hb]
  linarith only [mul_le_mul_of_nonneg_right h₁ hb.le,mul_le_mul_of_nonneg_left h₄
    (mul_pos (exp_pos (slack k/2)) (φ_pos (base k))).le]


theorem Gauge.penalty (G : Gauge k c v t p z) (hη : 0 < η)
    (hs : p ≤ 4*(1+η)*share k t) :
    v*p ≤ (8*(1+η)*(φ t/(c*t)))*(M k*(1-c)) := by
  have ht := G.pos
  have hv := G.rad
  have hc : 0 < c := by linarith only [G.cos]
  have hu := u_pos G.odd.pos
  have h₁ : u k*c=M k*(v*t) := by rw [G.slope,M]; ring
  have h₂ : v^2 ≤ 2*(1-c) := by linarith only [G.circle,sq_nonneg (1-c)]
  apply (mul_le_mul_of_nonneg_left hs hv.le).trans
  unfold share
  have h₃ := φ_pos t
  have h₄ := M_pos G.odd.pos
  field_simp
  linarith only [congrArg (fun z => z*v) h₁,mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ M k*t)]

theorem Gauge.rate_upper (G : Gauge k c v t p z) (ht : 1 ≤ t) (he : 0 < ε)
    (hp : p ≤ 6*exp (-(t^2/2))) (hs : p ≤ 4*(1+ε/64)*share k t)
    (hm : rowRate k ε*factorK k (ε/64) ≤ 16+ε) :
    M k*(2*(1-c)) ≤ rowRate k ε*(M k-z) := by
  have h₁ := G.penalty (by positivity : 0 < ε/64) hs
  have h₂ : v*p ≤ (factorK k (ε/64)*rate k)*(M k*(1-c)) := by
    apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (M_pos G.odd.pos).le
      (sub_nonneg.mpr G.upper.le))
    unfold factorK
    linarith only [mul_le_mul_of_nonneg_left (G.price ht hp)
      (by positivity : 0 ≤ 8*(1+ε/64))]
  have hp' := rate_pos k
  have h₃ : rowRate k ε*(v*p) ≤ (16+ε)*rate k*(M k*(1-c)) := by
    have hh : 0 ≤ rowRate k ε := by unfold rowRate; positivity
    linarith only [mul_le_mul_of_nonneg_left h₂ hh,mul_le_mul_of_nonneg_right hm
      (mul_nonneg hp'.le (mul_nonneg (M_pos G.odd.pos).le (sub_nonneg.mpr G.upper.le)))]
  rw [G.value]
  unfold rowRate at h₃ ⊢
  linarith only [h₃]

end SmallCaps.RowSharp

