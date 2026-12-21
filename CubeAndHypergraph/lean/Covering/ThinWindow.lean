import Covering.FlatThreshold

/-! At a zero-variance branch the loss of order d log(d+1) in the
unscaled demand matters. Hold the relative error fixed through rounding. -/
open Finset Filter Topology Real
noncomputable section
namespace Covers.Product
open Gauss Law

def work (d : ℕ) : ℝ := d * log (d+1)
def priceAt (b r v : ℕ) (e : ℝ) := 3*D b r v/e^2

lemma work_half {d : ℕ} (hd : 0 < d) : 1/2 ≤ work d := by
  have hu : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl := half_log_two.trans (log_le_log (by norm_num) (show 2 ≤ (d:ℝ)+1 by linarith))
  exact hl.trans (le_mul_of_one_le_left (by linarith) hu)

lemma work_pos {d : ℕ} (hd : 0 < d) : 0 < work d :=
  lt_of_lt_of_le (by norm_num) (work_half hd)

lemma priceAt_pos (b r v : ℕ) {e : ℝ} (he : 0 < e) : 0 < priceAt b r v e :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (D_ge ..))) (by positivity)

lemma thin_budget (b r v : ℕ) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) {d : ℕ}
    (hd : 0 < d) (hs : slack d ≤ e) (hd' : 3/e^2 ≤ (d:ℝ)+1) :
    let k := priceAt b r v e * work d
    1 ≤ k ∧ k ≤ budget b r v d ∧
      (d:ℝ)*v*log (hostSize b r d) - log e ≤ e^2*k/8 := by
  intro k
  have hp : 0 < D b r v := zero_lt_one.trans_le (D_ge ..)
  have sp : 0 < (palette b r : ℝ) := by exact_mod_cast palette_pos b r
  have hu : (1:ℝ) ≤ d := by exact_mod_cast hd
  have wh := work_half hd
  have wp := work_pos hd
  have lp := log_nonneg (show (1:ℝ) ≤ palette b r by exact_mod_cast palette_pos b r)
  have lw : log (d+1:ℝ) ≤ work d :=
    le_mul_of_one_le_left (log_nonneg (by simp)) hu
  have ek : e^2*k = 3*D b r v*work d := by
    unfold k priceAt
    field_simp
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < e^2)
    rw [ek]
    nlinarith [D_ge b r v]
  · have hw : work d ≤ ((d:ℝ)+1)^2 := by
      have h : log (d+1:ℝ) ≤ d+1 := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      unfold work
      rw [pow_two]
      exact mul_le_mul (by linarith) h (log_nonneg (by simp)) (by positivity)
    unfold k priceAt budget
    rw [mul_div_right_comm, mul_comm _ (D b r v),pow_succ' ((d:ℝ)+1) 2,← mul_assoc]
    gcongr
  · have hlog : -log e ≤ work d := by
      have hh := neg_le_neg (log_le_log (slack_pos d) hs)
      rw [slack,one_div,log_inv,neg_neg,Real.log_sqrt (by positivity)] at hh
      linarith
    have w₁ : (d:ℝ)*log (palette b r) ≤ 2*work d*log (palette b r) := by
      apply mul_le_mul_of_nonneg_right _ lp
      have ht := half_log_two.trans (log_le_log (by norm_num) (show 2 ≤ (d:ℝ)+1 by linarith))
      unfold work
      nlinarith
    have h₀ : (d:ℝ)*log (hostSize b r d) ≤ 3*(log (palette b r)+3)*work d := by
      unfold hostSize
      push_cast
      rw [log_mul sp.ne' (by positivity),log_pow]
      norm_num
      have := mul_nonneg lp wp.le
      dsimp [work] at *
      nlinarith
    rw [ek,D]
    linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) v)]

lemma eventual_decay {b : ℕ} (hb : 2 ≤ b) (r v : ℕ) :
    ∀ᶠ d in atTop, log (2*(b:ℝ)^2)+shift b r v d ≤ Blocks.gap b * d := by
  have h := (const_sqrt (log (2*(b:ℝ)^2))).add (shift_lim b r v)
  rw [add_zero] at h
  have hp := Blocks.gap_pos (show 1 ≤ b by omega)
  filter_upwards [h.eventually (gt_mem_nhds hp),eventually_gt_atTop 0] with d h₁ hd
  have hr : √(d:ℝ) ≤ d := by
    have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ d)]
  rw [← add_div,div_lt_iff₀ (by positivity)] at h₁
  exact (add_le_add le_rfl (shift_le hb ..)).trans
    (h₁.le.trans (mul_le_mul_of_nonneg_left hr hp.le))

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
    (G : J → Finset W) (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
    (t : ℕ → ℕ) (ht : ∀ d, 0 < d → 1 ≤ t d ∧ t d ≤ Fintype.card J^d)

def clear := Tendsto (fun d => gapLog G t d - log (work d)) atTop atTop

lemma active_of_clear (hc : clear G t)
    (hsize : ∀ d, 0 < d → t d ≤ Fintype.card J^d) : 2 ≤ homNumber G := by
  by_contra! hh
  obtain ⟨f,hf,hs⟩ := realizedOnVertices G
  have e (i j) : (G j).val.map f = (G i).val.map f :=
    card_le_one.mp (hs.trans (by omega)) _ (mem_image_of_mem _ (mem_univ _))
      _ (mem_image_of_mem _ (mem_univ _))
  have he : mProfile G f = log (Fintype.card J) := by
    unfold mProfile
    rw [← (flat J).const (log (Fintype.card J))]
    apply Law.congr
    intro i
    have eq : Cap.fiber (fun j => (G j).val.map f) ((G i).val.map f) = univ :=
      filter_true_of_mem fun j _ => e i j
    rw [logMultiplicity,surprisal,eq,card_univ]
  have l := (peak_spec G).2 f hf
  rw [he] at l
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop 0).and
    (hc.eventually (eventually_gt_atTop (-log (1/2))))).exists
  have hu : 0 < t d ∨ t d = 0 := by omega
  have hlog : log (t d) ≤ d * log (Fintype.card J) := by
    rw [← log_pow]
    rcases hu with p|p
    · exact log_le_log (by positivity) (by exact_mod_cast hsize d hd)
    rw [p,Nat.cast_zero,log_zero]
    exact log_nonneg (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := J)))
  have b := log_le_log (by norm_num : (0:ℝ) < 1/2) (work_half hd)
  unfold gapLog at h
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) d)]

include inj rank ht
lemma thin_lower (b : ℕ) (hb : 2 ≤ b) (hJ : Fintype.card J ≤ b)
    (ha : 2 ≤ homNumber G) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) :
    ∀ᶠ d in atTop, ∃ f, valid (factors G d) f ∧
      F (factors G d) f (log (t d) - log (priceAt b r (Fintype.card W) e * work d)) ≤
        (1+7*e) * powerEff G r t d := by
  let v := Fintype.card W
  filter_upwards [eventually_gt_atTop 0,slack_lim.eventually (gt_mem_nhds he),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (3/e^2)),
    eventual_decay hb r v] with d hd hs hd' decay
  have R : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  have H : t d ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using (ht d hd).2
  obtain ⟨hk,hb',hen⟩ := thin_budget b r v he he' hd hs.le (by linarith)
  apply eff_lower_cdf (factors G d) (fun _ => inj) R (ht d hd).1 H hk
  apply interpolate_spread (factors G d) hb (fun _ => hJ) (fun _ => inj) R
    (ht d hd).1 H he he' hk (Nat.mul_pos (palette_pos b r)
      (show 0 < (d+1)^3 by positivity)) _ _ univ (fun _ _ => ha)
  · rw [card_univ,Fintype.card_fin]
    apply le_trans _ (decay_of_shift hb decay)
    gcongr
  · exact (window_space b (le_refl (d*r))).trans (mul_le_mul_of_nonneg_right hs.le (by positivity))
  · rw [Fintype.card_fin]
    exact hen

lemma clear_cut (hc : clear G t) {x z : ℝ} (hx : x < z)
    (hsd : sd (sMinus G) (sPlus G) z = 0) :
    ∀ᶠ d in atTop, Φ x < powerEff G r t d := by
  have hl := strict hx
  let e := (Φ z - Φ x)/14
  have he : 0 < e := by unfold e; linarith
  have he' : e ≤ 1/2 := by unfold e; linarith [(mem z).2,(mem x).1]
  let b := max 2 (Fintype.card J)
  let v := Fintype.card W
  have hb : 2 ≤ b := le_max_left ..
  have hJ : Fintype.card J ≤ b := le_max_right ..
  have ha := active_of_clear G t hc (fun d hd => (ht d hd).2)
  have l := thin_lower G inj rank t ht b hb hJ ha he he'
  have h := hc.eventually (eventually_ge_atTop
    (log (priceAt b r v e) + penalty G*z^2/4 + C z * width b))
  filter_upwards [l,h,slack_small z,power_closed G inj rank t ht,eventually_gt_atTop 0]
    with d hd h₁ h₂ h₃ hd'
  obtain ⟨f,hf,hv⟩ := hd
  have hs := (profile_quantile (factors G d) (b := b) (by omega) (fun _ => hJ)
    f z (by simpa using h₂)).2
  have hq := ((Q_spec (factors G d) z).2 f hf).trans
    (envelope (factors G d) (penalty_nn G) (fun _ => le_rfl) z).2
  rw [reference_power,sd_power,hsd,mul_zero,zero_mul,add_zero] at hq
  have le : position (factors G d) z f + C z*width b ≤
      log (t d) - log (priceAt b r (Fintype.card W) e * work d) := by
    rw [log_mul (priceAt_pos _ _ _ he).ne' (work_pos hd').ne']
    unfold gapLog at h₁
    dsimp [v] at h₁
    linarith
  have h4 := hs.trans_le (((flat _).cdf_mono (logMass (factors G d) f) le).trans hv)
  have hee : 14*e = Φ z-Φ x := by unfold e; ring
  linarith [(mul_le_mul_of_nonneg_left h₃.2 he.le), slack_pos (Fintype.card (Fin d))]

theorem clear_sharp (hc : clear G t) (hz : sPlus G = 0) :
    Tendsto (relative G r t) atTop (𝓝 1) := by
  suffices h : Tendsto (powerEff G r t) atTop (𝓝 1) from by
    simpa using (flip G one_ne_zero).mp h
  have lz : sMinus G = 0 := le_antisymm ((s_order G).trans_eq hz) (sqrt_nonneg _)
  apply limit_by_cuts ⟨zero_le_one,le_rfl⟩ (power_closed G inj rank t ht)
  · exact fun z hz' => ((mem z).2.not_ge hz'.le).elim
  intro z _
  apply clear_cut G inj rank t ht hc (z := z+1) (by linarith)
  simp [sd,lz,hz]

theorem clear_two (hc : clear G t) (hz : sMinus G = 0) (hp : 0 < sPlus G)
    (hy : Tendsto (drift G t) atTop (𝓝 0)) :
    Tendsto (relative G r t) atTop (𝓝 2) := by
  suffices h : Tendsto (powerEff G r t) atTop (𝓝 (Φ 0)) from by
    simpa [half] using (flip G (mem 0).1.ne').mp h
  apply limit_by_cuts ⟨(mem 0).1.le,(mem 0).2.le⟩ (power_closed G inj rank t ht)
  · intro z h
    have hz' := strict.lt_iff_lt.mp h
    have hl := hy.add (loss_lim G r z)
    rw [add_zero] at hl
    filter_upwards [ev_power G inj rank t ht z,hl.eventually (gt_mem_nhds (mul_pos hz' hp))]
      with d hd hv
    apply hd.1
    rw [sd,if_pos hz'.le]
    exact le_sub_iff_add_le.mpr hv.le
  intro z h
  have hz' := strict.lt_iff_lt.mp h
  apply clear_cut G inj rank t ht hc (z := z/2) (by linarith)
  rwa [sd,if_neg (by linarith)]

end Covers.Product
