import SmallCaps.NearestVote
import SmallCaps.SwitchExact

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch

/-- An extremizing family can be taken among the balanced monotone
thresholds. This test compares it with every signed majority. -/
def voteExample (k : ℕ) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (t : ℝ), 0 < t ∧ t ∉ bad k ∧
    Good (threshold k n t) ∧ cap (coeff (threshold k n t)) (u k) ∧
    V (k+2) < W (threshold k n t) ∧ W (threshold k n t) < V k ∧
    ∀ g, majority k g → b*(V k-W (threshold k n t)) <
      u k * E (fun x => |threshold k n t x-g x|)

theorem score_vote (k : ℕ) (t : ℝ) : score k t = Fval k t := rfl

def voteTails (k : ℕ) (b t : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Good (threshold k n t) ∧ cap (coeff (threshold k n t)) (u k) ∧
    V (k+2) < W (threshold k n t) ∧ W (threshold k n t) < V k ∧
    ∀ g, majority k g → b*(V k-W (threshold k n t)) <
      u k * E (fun x => |threshold k n t x-g x|)

/-- The slope can be arbitrarily close to the switch from above.
For each such chosen slope all sufficiently long tails work. -/
def voteFamily (k : ℕ) (b y : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t, y < t ∧ t < y + δ ∧ 0 < t ∧ t ∉ bad k ∧ voteTails k b t

theorem voteFamily.example_exists (hf : voteFamily k b y) : voteExample k b := by
  obtain ⟨t,_,_,ht,hd,he⟩ := hf 1 one_pos
  obtain ⟨n,hn⟩ := he.exists
  exact ⟨n,t,ht,hd,hn⟩

theorem vote_tails (ho : Odd k) (ht : 0 < t) (hd : t ∉ bad k)
    (hv : V (k+2) < Fval k t) (hu : Fval k t < V k)
    (hl : loss k t < u k/2)
    (he : b*(V k-Fval k t) < u k*(loss k t-4*k*exp (-4*t^2))) :
    voteTails k b t := by
  have hw : Tendsto (fun n => W (threshold k n t)) atTop (𝓝 (Fval k t)) :=
    threshold_limit ho.pos ht
  have ha : Tendsto (fun n => k*u k-active k n t) atTop (𝓝 (loss k t)) :=
    (active_limit k ht).const_sub _
  have hq := (hw.const_sub (V k)).const_mul b
  have hr := (ha.sub_const (4*k*exp (-4*t^2))).const_mul (u k)
  have hc : corr k t < k*u k := sub_pos.mp (loss_pos ho t)
  filter_upwards [threshold_cap ho ht hc,hw.eventually_const_lt hv,hw.eventually_lt_const hu,
    ha.eventually_lt_const hl,hq.eventually_lt hr he] with n hc' hv' hu' hl' he'
  exact ⟨good_hybrid ho ht hd n,hc',hv',hu',fun _ hg =>
    he'.trans_le (mul_le_mul_of_nonneg_left (head_closest ho hg ht hl'.le) (u_pos ho.pos).le)⟩

theorem vote_example_at (ho : Odd k) (ht : 0 < t) (hd : t ∉ bad k)
    (hv : V (k+2) < Fval k t) (hu : Fval k t < V k)
    (hl : loss k t < u k/2)
    (he : b*(V k-Fval k t) < u k*(loss k t-4*k*exp (-4*t^2))) :
    voteExample k b := by
  obtain ⟨n,hn⟩ := (vote_tails ho ht hd hv hu hl he).exists
  exact ⟨n,t,ht,hd,hn⟩

theorem vote_family_root (H : Roots k x y) (hk : 15 ≤ k)
    (he : b*(V k-V (k+2)) < u k*(loss k y-4*k*exp (-4*y^2))) :
    voteFamily k b y := by
  intro δ hδ
  have ho := H.odd
  have hv : V (k+2) < V k := by
    rw [← sub_pos,V_drop ho]
    have := ho.pos
    have := u_pos ho.pos
    have := aStar_pos k
    positivity
  have hl : loss k y < u k/2 := by
    apply (H.loss_half hk).trans_lt
    have hh := (aStar_upper ho.pos).trans_le
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<15) (by exact_mod_cast hk))
    linarith only [mul_lt_mul_of_pos_right hh (u_pos ho.pos),u_pos ho.pos]
  have hs : Tendsto (Fval k) (𝓝[>] y) (𝓝 (V (k+2))) := by
    rw [← H.F]
    exact (score_continuous k).continuousWithinAt
  have hL : Tendsto (loss k) (𝓝[>] y) (𝓝 (loss k y)) :=
    (continuous_const.sub (corr_continuous k)).continuousWithinAt
  have ht : Tendsto (fun t : ℝ => 4*k*exp (-4*t^2)) (𝓝[>] y) (𝓝 (4*k*exp (-4*y^2))) :=
    Continuous.continuousWithinAt (by fun_prop)
  have h₁ := ((hs.const_sub (V k)).const_mul b).eventually_lt
    ((hL.sub ht).const_mul (u k)) he
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] y, y < t := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h₂.and ((hs.eventually_lt_const hv).and ((hL.eventually_lt_const hl).and h₁)))
  obtain ⟨t,hd,ht⟩ := (bad_dense k).exists_between (lt_min hr (lt_add_of_pos_right y hδ))
  obtain ⟨h,hu,hl',he'⟩ := hr' ⟨ht.1, (lt_min_iff.mp ht.2).1⟩
  have hp := H.pos.trans h
  exact ⟨t,h,(lt_min_iff.mp ht.2).2,hp,hd,
    vote_tails ho hp hd (H.F.symm.trans_lt (Fval_mono ho H.pos.le hp.le h)) hu hl' he'⟩

theorem vote_example_root (H : Roots k x y) (hk : 15 ≤ k)
    (he : b*(V k-V (k+2)) < u k*(loss k y-4*k*exp (-4*y^2))) :
    voteExample k b := (vote_family_root H hk he).example_exists

/-- Write the remainder after multiplication by 8k. -/
def voteRate (k : ℕ) (ε : ℝ) :=
  1/2+(2*log k-log (log k)+2+log (16/π)+ε)/(8*k)

theorem odd_track : ∃ X Y : ℕ → ℝ, Track (atTop ⊓ 𝓟 {k : ℕ | Odd k}) id X Y := by
  have h : ∀ k : ℕ, ∃ x y, Odd k → Roots k x y := by
    intro k
    by_cases ho : Odd k
    · obtain ⟨x,y,hh⟩ := roots ho
      exact ⟨x,y,fun _ => hh⟩
    exact ⟨0,0,fun hh => (ho hh).elim⟩
  choose X Y h using h
  exact ⟨X,Y,tendsto_id.mono_left inf_le_left,
    eventually_inf_principal.mpr (Eventually.of_forall fun k => h k)⟩


theorem switch_size (ho : Odd k) : 1/8 ≤ (k:ℝ)^2*(k*u k*aStar k) := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast ho.pos
  have hp := u_pos ho.pos
  have h₁ : (1:ℝ)/2 ≤ k*u k := (M_half ho).le.trans
    (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) hp.le)
  rw [aStar]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (k:ℝ)),
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1)
      (show (k:ℝ)+1 ≤ 2*k by linarith only [hk]) 2]

theorem switch_mesh_bound (hk : 0 < k) (hy : 0 < y)
    (hl : 2*log k/y^2 ≤ 4/3) : exp (-4*y^2) ≤ 1/(k:ℝ)^6 := by
  rw [div_le_iff₀ (by positivity)] at hl
  rw [one_div,← exp_log (by positivity : (0:ℝ)<(k:ℝ)^6),log_pow,← exp_neg,exp_le_exp]
  push_cast
  linarith only [hl]

theorem switch_leak (H : Roots k x y)
    (hl : 2*log k/y^2 ≤ 4/3) :
    8*k*(4*k*exp (-4*y^2))/(k*u k*aStar k) ≤ 256/k := by
  have hk := H.odd.pos
  have hu := u_pos hk
  have hs := aStar_pos k
  have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (b:=8*k*(4*k*(1/(k:ℝ)^6)))
  · gcongr
    exact switch_mesh_bound hk H.pos hl
  field_simp
  linarith only [switch_size H.odd,
    mul_le_mul_of_nonneg_right (show (k:ℝ)^2 ≤ (k:ℝ)^3 by
      exact pow_le_pow_right₀ hm (by decide))
      (by positivity : (0:ℝ) ≤ k*u k*aStar k)]

theorem vote_root_margin (H : Roots k x y)
    (hl : 2*log k/y^2 ≤ 4/3) (hk : 256/(k:ℝ) < ε/2)
    (hr : 2+log (16/π)-ε/2 < 4*k*(relative k y-1)-2*log k+log (log k)) :
    voteRate k (-ε)*(V k-V (k+2)) < u k*(loss k y-4*k*exp (-4*y^2)) := by
  have hp := H.odd.pos
  have hu := u_pos hp
  have hs := aStar_pos k
  have hx := (switch_leak H hl).trans_lt hk
  have h : voteRate k (-ε) < (loss k y-4*k*exp (-4*y^2))/(k*u k*aStar k) := by
    rw [voteRate]
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 8*k by positivity)
    rw [mul_add, mul_div_cancel₀ _ (by positivity),sub_div,mul_sub,← mul_div_assoc,
      ← mul_div_assoc]
    unfold relative at hr
    simp only [div_eq_mul_inv _ (k*u k*aStar k)] at hr hx ⊢
    linarith only [hx,hr]
  rw [V_drop H.odd]
  rw [lt_div_iff₀ (by positivity)] at h
  linarith only [mul_lt_mul_of_pos_left h hu]

theorem vote_families (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k → ∀ x y, Roots k x y → voteFamily k (voteRate k (-ε)) y := by
  obtain ⟨X,Y,H⟩ := odd_track
  apply (eventually_inf_principal (s:= {k : ℕ | Odd k})).mp
  have h₁ := (tendsto_const_nhds (x:=(256:ℝ))).div_atTop H.grow
  filter_upwards [H.roots,H.top.eventually (eventually_ge_atTop 15),
    H.log_scale.eventually_lt_const (by norm_num : (1:ℝ)<4/3),
    h₁.eventually_lt_const (half_pos he),
    H.F_correction.eventually_const_lt (sub_lt_self _ (half_pos he))]
    with k hk hm hl hs hr
  intro x y h
  rw [(hk.unique h).2]
  exact vote_family_root hk hm (vote_root_margin hk hl.le hs hr)

theorem vote_examples (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k → voteExample k (voteRate k (-ε)) := by
  filter_upwards [vote_families he] with k hk ho
  obtain ⟨x,y,h⟩ := roots ho
  exact (hk ho x y h).example_exists


theorem sharp_width_F_lower (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Odd m →
    Finterval m (u (m+2)) ∧ ∀ t, slope m (u (m+2)) t →
      ∃ (n : ℕ) (f : Cube n → ℝ), Good f ∧ cap (coeff f) (u (m+2)) ∧
        max (V (m+4)) (J m (u (m+2)) t) < W f ∧ W f < V (m+2) ∧
        ∀ g, majority (m+2) g →
          voteRate (m+2) (-ε)*(V (m+2)-W f) < u (m+2)*E (fun x => |f x-g x|) := by
  have hl : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m+2 by omega) tendsto_id
  filter_upwards [hl.eventually (vote_examples he),eventually_ge_atTop 56000]
    with m hv hm ho
  refine ⟨lower_Finterval ho,fun t ht => ?_⟩
  obtain ⟨n,s,_,_,hf,hc,hw,hv',he'⟩ := hv (odd_shift ho 1)
  rw [max_eq_left (outside_lower_F ho hm ht).le]
  exact ⟨_,_,hf,hc,hw,hv',he'⟩

end SmallCaps

