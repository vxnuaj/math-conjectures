import SmallCaps.SliceError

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

theorem bound_at_scale (he : s.card=k) (ho : Odd k) (ht : 8 ≤ t)
    (hk : t^12 ≤ (k:ℝ)) (hl : log 16000+log k+4 ≤ t^2)
    (hf : bounded f) (hw : 0 < W f) (hn : Near (direction f) s h)
    (hp : V (k+2) < W f)
    (hc : u k*voteCost f s (direction f) ≤ coarse k*(V k-W f)) :
    u k * E (fun x => |f x - sg (block s (direction f) x)|) ≤
      (1/2+(4*coarse k*charge k t)/(8*k))*(V k-W f) := by
  subst k
  have ht' : 0 < t := by linarith
  have hu := u_pos ho.pos
  have hm : (0:ℝ)<s.card := Nat.cast_pos.mpr ho.pos
  have hq := charge_pos ho.pos ht'
  have h₀ : 0 ≤ log s.card := log_nonneg (by exact_mod_cast ho.pos)
  have h₁ : 0 ≤ coarse s.card := by unfold coarse; positivity
  let a := voteCost f s (direction f)
  have ha : 0 ≤ a := voteCost_nonneg _ _ _
  have hz : 0 ≤ V s.card-W f := by
    have hl' := hn.voteCost_bound hw hf
    change 2*u s.card*a ≤ _ at hl'
    linarith only [mul_nonneg hu.le ha,hl']
  apply (mul_le_mul_of_nonneg_left (voteCost_l1 ho f (direction f)) hu.le).trans
  change u s.card*a ≤ _
  rcases ha.eq_or_lt with hₐ|hₐ
  · rw [← hₐ,mul_zero]
    positivity
  have hs : (s.card:ℝ)*(V s.card-W f) ≤ u s.card^2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hp.le _) hm.le).trans (V_next_bound ho).le
  change u s.card*a ≤ _ at hc
  have hx : (s.card:ℝ)*a/u s.card ≤ coarse s.card := by
    rw [div_le_iff₀ hu]
    apply le_of_mul_le_mul_left _ hu
    linarith only [mul_le_mul_of_nonneg_left hc hm.le,mul_le_mul_of_nonneg_left hs h₁]
  have hh : (s.card:ℝ)*W (fun x => f x-sg (block s (direction f) x)) ≤
      charge s.card t*u s.card*a := by
    rcases le_total ((s.card:ℝ)*a/u s.card) (1/4) with h|h
    · have h₂ : a ≤ 2*u s.card := by
        rw [div_le_iff₀ hu] at h
        linarith only [h,hu,le_mul_of_one_le_left hₐ.le
          (show (1:ℝ) ≤ s.card by exact_mod_cast ho.pos)]
      have h₃ : t^2/2 ≤ charge s.card t := by
        have h₄ : 0 < price s.card t := div_pos (mul_pos hm (toll_pos _ _)) hu
        unfold charge coarse
        linarith only [mul_nonneg (sq_nonneg t) (div_nonneg h₀ hm.le),
          mul_pos ht' h₄,sq_nonneg (price s.card t)]
      exact (small_error ho.pos hl hₐ hu h (weighted_entropy ho (direction f)
        (fun x => (abs_sub _ _).trans (by linarith only [hf x,sg_bound (block s (direction f) x)]))
        rfl hₐ h₂)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₃ hu.le) hₐ.le)
    exact large_error ht' hₐ h hx ho.pos (level_one ho ht hk hf (direction f))
  have hid := voteCost_identity ho hf (direction f)
  change _ = 2*u s.card*a-_ at hid
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left hc hq.le,
    congrArg (fun z => (s.card:ℝ)*z) hid]

variable {X Y : ι → ℝ}

theorem sharp_margin (H : Track F N X Y) (he : 0 < ε) :
    ∀ᶠ i in F, 1/2+(4*coarse (N i)*charge (N i) (Y i))/(8*N i) ≤ voteRate (N i) ε := by
  have h := (charge_exact H).add H.F_log
  filter_upwards [H.roots,h.eventually_lt_const (lt_add_of_pos_right _ he)] with i hi hh
  unfold voteRate
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hh]

def closeVotes (k : ℕ) (ε : ℝ) : Prop :=
  ∀ {n : ℕ} (f : Cube n → ℝ) (s : Finset (Fin n)) (h : ℝ),
    s.card=k → bounded f → 0 < W f → Near (direction f) s h → V (k+2) < W f →
    u k * E (fun x => |f x-sg (block s (direction f) x)|) ≤ voteRate k ε*(V k-W f)

theorem tight_votes (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, Odd k → closeVotes k ε := by
  obtain ⟨X,Y,H⟩ := odd_track
  apply (eventually_inf_principal (s:={k : ℕ | Odd k})).mp
  have h₁ := H.grow.eventually (vote_modulus (by norm_num : (0:ℝ)<3/4))
  have h₂ := (power_scale H 6).eventually_lt_const (by norm_num : (0:ℝ)<1)
  have h₃ := H.log_scale.eventually_lt_const (by norm_num : (1:ℝ)<4/3)
  have h₄ := (square_infty H.y_infty).eventually (eventually_ge_atTop (3*(log 16000+4)))
  filter_upwards [H.roots,H.y_infty.eventually (eventually_ge_atTop 8),h₁,h₂,h₃,h₄,
    sharp_margin H he] with k hk ht hC hp hl hh hm
  intro n f s h hs hf hw hn hgap
  change Roots k _ _ at hk
  have hkn := hk.odd.pos
  have hkr : 0 < (k:ℝ) := by positivity
  have hy := hk.pos
  have hx : Y k^12 ≤ (k:ℝ) := (div_lt_one hkr).mp hp |>.le
  have hlog : log 16000 + log k + 4 ≤ (Y k)^2 := by
    have h₅ : 2*log k/(Y k)^2 < 4/3 := hl
    rw [div_lt_iff₀ (by positivity)] at h₅
    linarith only [h₅,show 3*(log 16000+4) ≤ Y k^2 from hh]
  have hs' : (V s.card-W f)*k ≤ u s.card^2 := by
    rw [hs,mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hgap.le _) hkr.le).trans
      (V_next_bound hk.odd).le
  have hc := hC f s h hw hn hf hs'
  norm_num only [id_eq,show (1:ℝ)/4+3/4=1 by norm_num,one_mul,hs] at hc
  have hpos : 0 ≤ V k - W f := by
    have h₅ := hn.voteCost_bound hw hf
    rw [hs] at h₅
    linarith only [h₅,mul_nonneg (u_pos hkn).le (voteCost_nonneg f s (direction f))]
  exact (bound_at_scale hs hk.odd ht hx hlog hf hw hn hgap hc).trans
    (mul_le_mul_of_nonneg_right hm hpos)

/-- The upper estimate matches the finite-dimensional Good examples
including the constant term after multiplication by 8N. -/
theorem sharp_width_F_exact (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Odd m → ∀ {θ t : ℝ}, Finterval m θ → slope m θ t →
    ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
      max (V (m+4)) (J m θ t) < W f →
      ∃ g : Cube n → ℝ, majority (m+2) g ∧
        u (m+2)*E (fun x => |f x-g x|) ≤ voteRate (m+2) ε*(V (m+2)-W f) := by
  have hl : Tendsto (fun m : ℕ => m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ m+2 by omega) tendsto_id
  filter_upwards [hl.eventually (tight_votes he),eventually_ge_atTop 56000]
    with m H hm ho θ t hb ht n f hf hc hp
  have d : WidthData m (m+4) (1/14000) (263/60) :=
    explicit_band (r:=1) ho (by norm_num; exact hm)
  obtain ⟨hw,s,h,hs,hn⟩ := d.whole_F hb ht hf hc hp
  refine ⟨fun x => sg (block s (direction f) x),by
    simpa only [hs] using block_majority s (direction f) hn.odd,?_⟩
  exact H (odd_shift ho 1) f s h hs hf hw hn (max_lt_iff.mp hp).1

end SmallCaps.Slice

