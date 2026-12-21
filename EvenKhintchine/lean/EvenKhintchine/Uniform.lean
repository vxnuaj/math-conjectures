import EvenKhintchine.NoEscape

noncomputable section
namespace EK.Transition
open Real Filter Topology Set

/-- The best finite moment with a separate distance penalty at each family. -/
theorem split_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ p : ℝ, 2 < p → p < 3 → SplitGap (2*k+2) c p := by
  by_contra h
  let c (i : ℕ) := 1/((i:ℝ)+1)
  have fail (i : ℕ) : ∃ k ≥ i, ∃ (p : ℝ) (x : Config (2*k+2)), Beats x (c i) p := by
    have hc : 0 < c i := by unfold c;positivity
    by_contra hn
    refine h ⟨c i,hc,?_⟩
    filter_upwards [eventually_ge_atTop i] with k hk p hp hq a ha
    by_contra! ht
    exact hn ⟨k,hk,p,⟨a,ha⟩,hc,⟨hp,hq⟩,(max_lt_iff.mp ht).1,(max_lt_iff.mp ht).2⟩
  choose k hk p x hb using fail
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have ht : Tendsto (fun i => 2*k i+2) atTop atTop :=
    tendsto_atTop_mono (fun i => show i ≤ 2*k i+2 by linarith [hk i]) tendsto_id
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := (tendsto_natCast_atTop_atTop.comp (add_top tendsto_id 1)).const_div_atTop (1:ℝ)
    simpa [c,Function.comp_def] using hh
  let s : Failures := ⟨U,fun i => 2*k i+2,x,p,c,ht.mono_left hU,hc.mono_left hU,
    fun _ => even_E _,fun _ => by omega,hb⟩
  exact s.impossible

/-- The full odd theorem with one threshold and one positive stability coefficient
uniform in both dimension and exponent, and the strict logarithmic endpoint. -/
theorem uniform_odd : UniformOdd := by
  obtain ⟨c,hc,hg⟩ := split_gap
  obtain ⟨B,hB⟩ := ratio_bounds
  exact uniform_of_estimates ratio B c hc ratio_limit hB
    (hg.mono fun _ h p hp hq => (h p hp hq).gap hp hc.le)

end EK.Transition
