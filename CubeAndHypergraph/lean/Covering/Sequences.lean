import Covering.Transition

/-! Products of varying factors. We allow the vertex, edge and rank bounds
and the tilt penalties to vary with dimension. -/
open Filter Topology Finset Real
noncomputable section
namespace Covers.Product
open Gauss

def negligible (b r v : ℕ → ℕ) (c s : ℕ → ℝ) :=
  (∀ᶠ d in atTop, 0 < s d) ∧
  ∀ z : ℝ, Tendsto (fun d => costShift (b d) (r d) (v d) d (c d) z / s d) atTop (𝓝 0)

lemma negligible_of_three {b r v : ℕ → ℕ} {c s : ℕ → ℝ}
    (hs : ∀ᶠ d in atTop, 0 < s d)
    (hc : Tendsto (fun d => c d / s d) atTop (𝓝 0))
    (hb : Tendsto (fun d => width (b d) / s d) atTop (𝓝 0))
    (hw : Tendsto (fun d => fullShift (b d) (r d) (v d) d / s d) atTop (𝓝 0)) :
    negligible b r v c s := by
  refine ⟨hs,fun z => ?_⟩
  have h := ((hc.const_mul (z^2/4)).add (hb.const_mul (C z))).add hw
  rw [mul_zero,mul_zero,add_zero,add_zero] at h
  exact h.congr fun _ => by unfold costShift; ring

lemma eventually_gt_eff {E X L U : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (he : ∀ᶠ d in atTop, E d ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ᶠ d in atTop, 0 < U d)
    (ha : ∀ z, Tendsto (fun d => a d z / U d) atTop (𝓝 0))
    (hc : ∀ z, ∀ᶠ d in atTop, comparison (E d) (X d) (L d) (U d) z (a d z)) :
    Tendsto E atTop (𝓝 1) ↔ Tendsto (fun d => X d / U d) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro b
    let z := max b 0 + 1
    have hz : 0 ≤ z := by unfold z; linarith [le_max_right b (0:ℝ)]
    filter_upwards [hs, hc z, (ha z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      h.eventually (lt_mem_nhds (mem z).2)] with d hd hh hh' he'
    have hp := mt hh.1 (not_lt.mpr (le_of_lt he'))
    rw [sd, if_pos hz, not_le] at hp
    rw [le_div_iff₀ hd]
    have h1 : a d z / U d < 1 := hh'
    rw [div_lt_iff₀ hd,one_mul] at h1
    have h2 : b+1 ≤ z := by unfold z; linarith [le_max_left b (0:ℝ)]
    linarith [mul_le_mul_of_nonneg_right h2 hd.le]
  intro h
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨z,hz,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and (top.eventually (lt_mem_nhds hb))).exists
    filter_upwards [hs, hc z, (ha z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      h.eventually (eventually_ge_atTop (z+1))] with d hd hh hh' he'
    apply lt_trans hb'
    apply hh.2
    rw [sd, if_pos hz]
    have h1 : a d z / U d < 1 := hh'
    have h2 : z+1 ≤ X d / U d := he'
    linarith [(div_lt_iff₀ hd).mp h1, (le_div_iff₀ hd).mp h2]
  intro b hb
  exact he.mono fun _ h => h.2.trans_lt hb

lemma eventually_lt_eff {E X L U : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    (he : ∀ᶠ d in atTop, E d ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ᶠ d in atTop, 0 < L d)
    (ha : ∀ z, Tendsto (fun d => a d z / L d) atTop (𝓝 0))
    (hc : ∀ z, ∀ᶠ d in atTop, comparison (E d) (X d) (L d) (U d) z (a d z)) :
    Tendsto E atTop (𝓝 0) ↔ Tendsto (fun d => X d / L d) atTop atBot := by
  constructor
  · intro h
    apply tendsto_atBot.2
    intro b
    let z := min b 0 - 1
    have hz : ¬0 ≤ z := by unfold z; linarith [min_le_right b (0:ℝ)]
    filter_upwards [hs, hc z, (ha z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      h.eventually (gt_mem_nhds (mem z).1)] with d hd hh hh' he'
    have hp := mt hh.2 (not_lt.mpr (le_of_lt he'))
    rw [sd, if_neg hz, not_le] at hp
    rw [div_le_iff₀ hd]
    have h1 : a d z / L d < 1 := hh'
    rw [div_lt_iff₀ hd,one_mul] at h1
    have h2 : z+1 ≤ b := by unfold z; linarith [min_le_left b (0:ℝ)]
    linarith [mul_le_mul_of_nonneg_right h2 hd.le]
  intro h
  apply tendsto_order.2
  constructor
  · intro b hb
    exact he.mono fun _ h => hb.trans_le h.1
  intro b hb
  obtain ⟨z,hz,hb'⟩ := ((eventually_lt_atBot (0:ℝ)).and (bot.eventually (gt_mem_nhds hb))).exists
  filter_upwards [hs, hc z, (ha z).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    h.eventually (eventually_le_atBot (z-1))] with d hd hh hh' he'
  apply lt_trans _ hb'
  apply hh.1
  rw [sd, if_neg (not_le.mpr hz)]
  have h1 : a d z / L d < 1 := hh'
  have h2 : X d / L d ≤ z-1 := he'
  linarith [(div_lt_iff₀ hd).mp h1, (div_le_iff₀ hd).mp h2]

variable {W : ℕ → Type} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    {E : ∀ n, Fin n → Type} [∀ n i, Fintype (E n i)] [∀ n i, Nonempty (E n i)]
    (A : ∀ n i, E n i → Finset (W n))
    {b R r t : ℕ → ℕ} {c : ℕ → ℝ}

def hypotheses (b R r t : ℕ → ℕ) (c : ℕ → ℝ) :=
  ∀ᶠ d in atTop, 2 ≤ b d ∧ (∀ i, Fintype.card (E d i) ≤ b d) ∧
    (∀ i, Function.Injective (A d i)) ∧ uniform (A d) (R d) ∧
    0 < t d ∧ t d ≤ Fintype.card (∀ i, E d i) ∧ R d ≤ d*r d ∧
    0 ≤ c d ∧ ∀ i, penalty (A d i) ≤ c d

def response (R t : ℕ → ℕ) (n : ℕ) := efficiency (A n) (R n) (t n)
def displacement (t : ℕ → ℕ) (n : ℕ) := log (t n) - centerPoint (A n)
def lowerSD (n : ℕ) := low (A n)
def upperSD (n : ℕ) := high (A n)
def vertexCount (W : ℕ → Type) [∀ d, Fintype (W d)] (d : ℕ) := Fintype.card (W d)

variable (hy : hypotheses A b R r t c)
include hy

lemma ev_mem : ∀ᶠ d in atTop, response A R t d ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [hy] with d h
  obtain ⟨_,_,inj,hr,ht,ht',_⟩ := h
  have hh := eff_mem (A d) inj hr ht ht'
  exact ⟨hh.1.le,hh.2⟩

lemma ev_comparison (z : ℝ) : ∀ᶠ d in atTop,
    comparison (response A R t d) (displacement A t d) (lowerSD A d) (upperSD A d) z
      (costShift (b d) (r d) (vertexCount W d) d (c d) z) := by
  filter_upwards [hy, eventually_ge_atTop 3, slack_small z] with d h hd he
  obtain ⟨hb,bd,inj,hr,ht,ht',hR,hc,hp⟩ := h
  simpa only [Fintype.card_fin,response,displacement,lowerSD,upperSD,vertexCount] using comparison_of_product (A d) hb bd inj hr ht ht'
    (by simpa using hd) (r := r d) (by simpa using hR) hc hp z (by simpa using he)

/-- Uniform over admissible demands. No convergence assumption on the displacement. -/
theorem mixed_gaussian (hl : negligible b r (vertexCount W) c (lowerSD A)) :
    Tendsto (fun d => Φ (standardized (lowerSD A d) (upperSD A d) (displacement A t d)) -
      response A R t d) atTop (𝓝 0) :=
  merge_comparison (ev_mem A hy) (hl.1.mono fun d hd => ⟨hd,sd_order (A d)⟩)
    hl.2 (ev_comparison A hy)

theorem mixed_sharp (hu : negligible b r (vertexCount W) c (upperSD A)) :
    Tendsto (response A R t) atTop (𝓝 1) ↔
    Tendsto (fun d => displacement A t d / upperSD A d) atTop atTop :=
  eventually_gt_eff (ev_mem A hy) hu.1 hu.2 (ev_comparison A hy)

theorem mixed_divergence (hl : negligible b r (vertexCount W) c (lowerSD A)) :
    Tendsto (response A R t) atTop (𝓝 0) ↔
    Tendsto (fun d => displacement A t d / lowerSD A d) atTop atBot :=
  eventually_lt_eff (ev_mem A hy) hl.1 hl.2 (ev_comparison A hy)

end Covers.Product
