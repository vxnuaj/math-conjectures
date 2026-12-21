import EvenKhintchine.Uniform

/-! Separation of the two extremal values on the scale of the transition. -/
noncomputable section
namespace EK.Transition
open Real Filter Topology Set
variable {k : ℕ} {p q b B : ℝ}

def phaseDistance (k : ℕ) (q p : ℝ) := |p-q| * level k

theorem level_top : Tendsto level atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp lengthO_top)

theorem level_pos (k : ℕ) : 0 < level k := log_pos (by exact_mod_cast (show 1 < 2*k+3 by omega))

theorem phaseDistance_nn (k : ℕ) (q p : ℝ) : 0 ≤ phaseDistance k q p :=
  mul_nonneg (abs_nonneg _) (level_pos k).le

theorem tilt_bound {f : ℝ → ℝ} (h : RatioBound k f B)
    (hl : 4*B ≤ level k) (hp : p ∈ Icc (2:ℝ) 3) (hq : q ∈ Icc (2:ℝ) 3)
    (he : (3-q)*level k = 2*f q) :
    |tilt k f p| ∈ Icc (phaseDistance k q p/4) (phaseDistance k q p) := by
  have hf : |f p - f q| ≤ phaseDistance k q p/4 := by
    unfold phaseDistance
    rcases le_total q p with hu|hu
    · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith only [h.lip q hq p hp hu,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
    · rw [abs_sub_comm,abs_sub_comm p q,abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith only [h.lip p hp q hq hu,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]
  have h1 : |(p-q)*level k/2| = phaseDistance k q p/2 := by
    rw [abs_div,abs_mul,abs_of_pos (level_pos k),abs_of_pos (by norm_num : (0:ℝ)<2)];rfl
  have h2 : tilt k f p = f p - f q + (p-q)*level k/2 := by unfold tilt;linarith
  rw [h2]
  constructor
  · linarith only [abs_add_le (f p-f q+(p-q)*level k/2) (-(f p-f q)),
      show |(f p-f q+(p-q)*level k/2) + -(f p-f q)| = phaseDistance k q p/2 by
        rw [show (f p-f q+(p-q)*level k/2) + -(f p-f q) = (p-q)*level k/2 by ring,h1],
      abs_neg (f p - f q),hf]
  · linarith only [abs_add_le (f p-f q) ((p-q)*level k/2), hf,h1,phaseDistance_nn k q p]

theorem tilt_log (hp : p ∈ Icc (2:ℝ) 3)
    (hT : 0 < Tbase (lengthE k) p) :
    tilt k (ratio k) p = log (Hbase (lengthE k) p) -
      log (rate (lengthO k) p * Tbase (lengthE k) p) := by
  have hr := (rate_bounds (m:=lengthO k) (by unfold lengthO;omega) hp).1
  rw [log_mul (by linarith) hT.ne',rate_log (by unfold lengthO;omega),tilt,ratio]
  change _ - (3-p)*level k/2 = _ - ((3-p)*level k/2 + _)
  ring

theorem tilt_candidate (hb : 0 < b)
    (hx : Hbase (lengthE k) p ∈ Icc b B) (hy : b ≤ Tbase (lengthE k) p)
    (hp : p ∈ Icc (2:ℝ) 3) :
    b*|tilt k (ratio k) p| ≤ |candidate (lengthE k) p| ∧
    (|tilt k (ratio k) p| ≤ 1 → |candidate (lengthE k) p| ≤
      B * exp 1 * |tilt k (ratio k) p|) := by
  rw [tilt_log hp (hb.trans_le hy)]
  let x := Hbase (lengthE k) p
  let y := rate (lengthO k) p * Tbase (lengthE k) p
  have hy' : b ≤ y := hy.trans (le_mul_of_one_le_left (hb.trans_le hy).le
    (rate_bounds (by unfold lengthO;omega) hp).1)
  change b * |log x - log y| ≤ |x-y| ∧ (|log x - log y| ≤ 1 → |x-y| ≤ _)
  refine ⟨by rw [mul_comm];exact (le_div_iff₀ hb).mp (log_lip hb hx.1 hy'),?_⟩
  intro h
  have px : 0 < x := hb.trans_le hx.1
  have py : 0 < y := hb.trans_le hy'
  obtain ⟨z,hz,he⟩ := exp_between (log x) (log y)
  rw [exp_log px,exp_log py] at he
  have h2 : z ≤ log x + 1 :=
    hz.2.trans (max_le (by linarith) (by linarith [(abs_le.mp h).1]))
  have h3 := exp_le_exp.mpr h2
  rw [exp_add,exp_log px] at h3
  rw [he,abs_mul,abs_of_pos (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h3.trans
    (mul_le_mul_of_nonneg_right hx.2 (exp_pos _).le)) (abs_nonneg _)

theorem Hbase_upper :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ p ∈ Icc (2:ℝ) 3, Hbase (lengthE k) p ≤ B := by
  refine ⟨area/24+1+8000*major,?_⟩
  filter_upwards [Hbase_three.eventually_le_const (show area/24 < area/24 + 1 by linarith),
    lengthE_top.eventually (eventually_ge_atTop 4096)] with k hk hm p hp
  have h := Hbase_lip hm p hp 3 (by norm_num)
  rw [abs_of_nonpos (sub_nonpos.mpr hp.2)] at h
  have h1 : 0 ≤ 8000*major := by have := major_nn; positivity
  linarith only [(abs_le.mp h).2,hk,mul_le_mul_of_nonneg_left (show -(p-3) ≤ 1 by
    linarith [hp.1]) h1]



def separatedBy (k : ℕ) (q b B : ℝ) :=
  ∀ p ∈ Ioo (2:ℝ) 3,
    let d := (lengthO k:ℝ)^2 * |moment (flat (lengthO k)) p - moment (flat (lengthE k)) p|
    let z := phaseDistance k q p
    (p-2)*(b*z) ≤ d ∧ (z ≤ 1 → d ≤ (p-2)*(B*z))

private theorem move_scale {X Y u v : ℝ} (hY : 0 ≤ Y)
    (hp : p ∈ Ioo (2:ℝ) 3)
    (he : X = constant p * Y) (hl : u ≤ X) :
    (p-2)*u ≤ Y ∧ (X ≤ v → Y ≤ (p-2)*(16*v)) := by
  have h := normalized_range hp.1 hp.2
  have ee : (p-2)*X = (p-2)*constant p * Y := by rw [he,mul_assoc]
  constructor
  · linarith only [ee,hY,mul_le_mul_of_nonneg_right h.2 hY,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.1.le)]
  · intro h'
    linarith only [ee,mul_le_mul_of_nonneg_right h.1 hY,
      mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hp.1.le)]

/-- The gap between the two candidates is at least linear in the scaled
distance to the crossing. The reverse bound holds in a unit window. -/
theorem phase_separation :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ k in atTop,
      ∀ q, Crossing (lengthE k) q → separatedBy k q b B := by
  obtain ⟨u,hu,hu'⟩ := Hbase_positive
  obtain ⟨v,hv'⟩ := Hbase_upper
  obtain ⟨L,hL⟩ := ratio_bounds
  let b := min u (floorJump/2)
  let B := |v|+1
  have hb : 0 < b := lt_min hu (by linarith [floorJump_pos])
  have hB : 0 < B := by unfold B;positivity
  refine ⟨b/4,16*(B*exp 1),by positivity,by positivity,?_⟩
  filter_upwards [hu',hv',hL,Tbase_positive,level_top.eventually (eventually_ge_atTop (4*L))]
    with k hk hu' h ht hl q hq p hp
  have hc : p ∈ Icc (2:ℝ) 3 := ⟨hp.1.le,hp.2.le⟩
  have eq : (3-q)*level k = 2*ratio k q := by
    obtain ⟨c,hh,he⟩ := h.agrees q ⟨hq.inside.1.le,hq.inside.2⟩
    rw [difference,if_neg hq.inside.1.ne',← lengthE,hq.tie,sub_self] at he
    have hf := (mul_eq_zero.mp he.symm).resolve_left hh.ne'
    unfold tilt at hf;linarith
  have h1 := tilt_bound h hl hc ⟨hq.inside.1.le,hq.inside.2.le⟩ eq
  have hx : Hbase (lengthE k) p ∈ Icc b B := ⟨(min_le_left _ _).trans (hk p hc),
    (hu' p hc).trans ((le_abs_self v).trans (by unfold B;linarith))⟩
  have h2 := tilt_candidate hb hx ((min_le_right _ _).trans (ht p hc)) hc
  have h3 : |candidate (lengthE k) p| = constant p *
      ((lengthO k:ℝ)^2 * |moment (flat (lengthO k)) p - moment (flat (lengthE k)) p|) := by
    rw [candidate_eq (by unfold lengthE;omega) hp.1 hp.2,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg _),abs_of_pos (constant_pos hp.1 hp.2),lengthO]
    ring
  have h4 : b/4*phaseDistance k q p ≤ |candidate (lengthE k) p| :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left h1.1 hb.le]) h2.1
  have h5 := move_scale (v := B*exp 1*phaseDistance k q p) (by positivity) hp h3 h4
  refine ⟨h5.1,fun h' => ?_⟩
  rw [mul_assoc 16]
  exact h5.2 ((h2.2 (h1.2.trans h')).trans
    (mul_le_mul_of_nonneg_left h1.2 (by positivity)))

end EK.Transition
