import Covering.Interlace

/-! Differentiability of the minimized rate at an exposed tilt and
a rigidity principle for one branch with two exposed tilts. -/
open Real Filter Set Topology
noncomputable section
namespace Covers.Product
open Tilt
variable {W J : Type} [Fintype J] [DecidableEq W] [Fintype W] [Nonempty J]
    {G : J → Finset W} {t s a b : ℝ}

lemma optimal.supports (h : optimal G t a) (s : ℝ) : rate G s ≤ rate G t - a*(s-t) := by
  obtain ⟨ha,f,hf,he⟩ := h
  have hx := (rate_spec G s).2 _ hf a ha
  unfold objective at he hx
  linarith

lemma optimal.order (h : optimal G t a) (k : optimal G s b) (h' : t < s) : a ≤ b := by
  by_contra! hh
  nlinarith only [h.supports s,k.supports t,mul_pos (sub_pos.mpr h') (sub_pos.mpr hh)]

lemma optimal.secant (h : optimal G t a) (k : optimal G s b) (h' : s ≠ t) :
    slope (rate G) t s ∈ Icc (min (-a) (-b)) (max (-a) (-b)) := by
  rw [slope_def_field]
  have h₁ := h.supports s
  have h₂ := k.supports t
  rcases h'.lt_or_gt with hl|hl
  · rw [mem_Icc]
    exact ⟨le_trans (min_le_left ..) ((le_div_iff_of_neg (sub_neg.mpr hl)).mpr (by linarith)),
      le_trans ((div_le_iff_of_neg (sub_neg.mpr hl)).mpr (by linarith)) (le_max_right ..)⟩
  exact ⟨le_trans (min_le_right ..) ((le_div_iff₀ (sub_pos.mpr hl)).mpr (by linarith)),
    le_trans ((div_le_iff₀ (sub_pos.mpr hl)).mpr (by linarith)) (le_max_left ..)⟩

theorem optimal.unique (h : optimal G t a) (hu : ∀ z, optimal G t z → z = a) :
    HasDerivAt (rate G) (-a) t := by
  choose u he using optimal_exists G
  have ht : Tendsto u (𝓝 t) (𝓝 a) := by
    apply tendsto_iff_forall_eventually_mem.mpr
    intro S hS
    obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp hS
    have hc := optimal_closed G (t-1) (t+1) _ (isCompact_Icc.inter_right ho.isClosed_compl :
      IsCompact (Icc (0:ℝ) 1 ∩ Uᶜ))
    have hm : t ∈ {x | x ∈ Icc (t-1) (t+1) ∧ ∃ z ∈ Icc (0:ℝ) 1 ∩ Uᶜ, optimal G x z}ᶜ := by
      rintro ⟨_,z,⟨_,hz⟩,hx⟩
      exact hz ((hu z hx).symm ▸ ha)
    filter_upwards [hc.isOpen_compl.mem_nhds hm,Icc_mem_nhds
      (by linarith : t-1 < t) (by linarith : t < t+1)] with x hx hx'
    exact hU (by by_contra hn; exact hx ⟨hx',u x,⟨(he x).1,hn⟩,he x⟩)
  have he' : ∀ᶠ x in 𝓝[≠] t,
      slope (rate G) t x ∈ Icc (min (-a) (-(u x))) (max (-a) (-(u x))) :=
    eventually_mem_nhdsWithin.mono fun x hx => h.secant (he x) hx
  have ht' := tendsto_nhdsWithin_of_tendsto_nhds (s := {t}ᶜ) ht.neg
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (he'.mono fun _ hx => hx.1)
    (he'.mono fun _ hx => hx.2)
  · simpa using (tendsto_const_nhds (x := -a)).min ht'
  · simpa using (tendsto_const_nhds (x := -a)).max ht'

theorem corner_iff : corner G t ↔ ¬DifferentiableAt ℝ (rate G) t := by
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨a,ha⟩ := optimal_exists G t
  by_cases he : ∀ b, optimal G t b → b = a
  · exact (h (ha.unique he).differentiableAt).elim
  push Not at he
  obtain ⟨b,hb,hne⟩ := he
  rcases hne.lt_or_gt with h'|h'
  · exact ⟨b,a,h',hb,ha⟩
  exact ⟨a,b,h',ha,hb⟩

end Covers.Product
