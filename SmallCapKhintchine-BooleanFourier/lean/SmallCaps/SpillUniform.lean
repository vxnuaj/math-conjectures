import SmallCaps.AtomUniform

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

open Slice

def share (k : ℕ) (t : ℝ) := u k*φ t/t^2

theorem share_pos (hk : 0 < k) (ht : 0 < t) : 0 < share k t :=
  div_pos (mul_pos (u_pos hk) (φ_pos _)) (by positivity)

theorem spill_small (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ k : ℕ, Odd k → (k:ℝ) ≤ 16*t^2 →
      exp (-(t^2/2))*exp (-c*t^2) ≤ η*share k t := by
  have h := (decay_rate hc 2).comp (tendsto_pow_atTop (by decide : 2≠0))
  filter_upwards [h.eventually_lt_const (by positivity : 0 < η/100),
    eventually_gt_atTop (0:ℝ)] with t ht hp k ho hk
  have hm : (1:ℝ) ≤ k := by exact_mod_cast ho.pos
  have hu := u_pos ho.pos
  have h₁ : (1:ℝ)/2 ≤ k*u k := (Switch.M_half ho).le.trans
    (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) hu.le)
  have h₂ : 1/2 ≤ 16*t^2*u k := h₁.trans (mul_le_mul_of_nonneg_right hk hu.le)
  have h₃ : √(2*π) ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_four]⟩
  simp only [Function.comp_def] at ht
  unfold share φ
  rw [neg_div]
  field_simp
  rw [mul_comm (t^2) c,← neg_mul]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity :
    0 ≤ (t^2)^2 * exp (-c*t^2)),ht,mul_le_mul_of_nonneg_left h₂ hη.le,hη]

def margin (η : ℝ) := (1+η)/(1-η)^2 + 2*η

theorem margin_exists (he : 0 < ε) : ∃ η, 0 < η ∧ η ≤ 1/2 ∧ margin η ≤ 1+ε := by
  have hm : Tendsto margin (𝓝[>] 0) (𝓝 1) := by
    have h : ContinuousAt margin 0 := by unfold margin; fun_prop (disch:=norm_num)
    have hz : margin 0=1 := by norm_num [margin]
    rw [← hz]
    exact h.continuousWithinAt
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hr : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1/2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  exact (hp.and ((hr.mono fun _ h => h.le).and
    ((hm.eventually_lt_const (lt_add_of_pos_right 1 he)).mono fun _ h => h.le))).exists

theorem spill_coeff (ho : Odd s.card) (hd : normSq d = 1) (hη : 0 < η) (hr : η ≤ 1/2)
    (ht : 10 ≤ t) (hk : (s.card:ℝ) ≤ 16*t^2)
    (hat : ∀ w : Vec n, slab s 1 1 (fun x => exp (lin w x)) ≤
      exp (normSq w/2)*((1+η)*u s.card))
    (h₀ : exp (-(t^2/2))*exp (-1*t^2) ≤ η*share s.card t)
    (h₁ : exp (-(t^2/2))*exp (-fee η*t^2) ≤ η*share s.card t) :
    E (fun x => spill t (plain s x) (lin d x)) ≤ 4*margin η*share s.card t := by
  have hp : 0 < t := by linarith
  have hn := share_pos ho.pos hp
  have he : exp (-4*t^2) ≤ η*share s.card t := by
    rw [← exp_add] at h₀
    exact (exp_le_exp.mpr (by linarith only [sq_nonneg t] :
      -4*t^2 ≤ -(t^2/2)+ -1*t^2)).trans h₀
  have h := spill_sum ho hd (by linarith : 1 ≤ t)
  have h₂ : 0 < 1-η := by linarith
  unfold margin
  rcases le_total (energy s d) (η^2/16) with ha|ha
  · have hh := small_active hat ht hη hr hk ha hd
    rw [show φ t/((1-η)*t)^2*((1+η)*u s.card) =
      (1+η)/(1-η)^2*share s.card t by unfold share; field_simp] at hh
    linarith only [h,he,hh,mul_pos hη hn]
  have hh := (heavy_cost hk ha hd (by linarith)).trans h₁
  linarith only [h,he,hh,mul_pos hη hn,
    show 0 ≤ (1+η)/(1-η)^2*share s.card t by positivity]

theorem spill_uniform (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k → ∀ {n : ℕ} (s : Finset (Fin n)), s.card=k →
    ∀ d : Vec n, normSq d = 1 → ∀ t : ℝ, 0 < t → (k:ℝ) ≤ 16*t^2 →
      E (fun x => spill t (plain s x) (lin d x)) ≤ 4*(1+ε)*share k t := by
  obtain ⟨η,hη,hr,hh⟩ := margin_exists he
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (10:ℝ)).and
    ((spill_small hη zero_lt_one).and (spill_small hη (fee_pos hη))))
  filter_upwards [atom_limit hη,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16*T^2))] with k ha h₀ ho n s hs d hd t ht hk
  have hx : T ≤ t := le_of_sq_le_sq (by linarith only [h₀,hk]) ht.le
  obtain ⟨h₁,h₂,h₃⟩ := hT t hx
  subst k
  exact (spill_coeff ho hd hη hr h₁ hk (ha ho s rfl) (h₂ _ ho hk) (h₃ _ ho hk)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
      (share_pos ho.pos ht).le)

end SmallCaps.RowSharp

