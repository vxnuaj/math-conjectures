import Covering.Gauss

/-! Recover uniform convergence of bounded quantities from strict
separations at fixed pairs of normal quantiles. -/
open Filter Topology
noncomputable section
namespace Covers.Gauss

theorem onto {p : ℝ} (h : p ∈ Set.Ioo (0:ℝ) 1) : ∃ z, Φ z = p := by
  obtain ⟨x,hx⟩ := (bot.eventually (gt_mem_nhds h.1)).exists
  obtain ⟨y,hy⟩ := (top.eventually (lt_mem_nhds h.2)).exists
  have he : x < y := strict.lt_iff_lt.mp ((show Φ x < p from hx).trans hy)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc he.le continuous.continuousOn
    (show p ∈ Set.Icc (Φ x) (Φ y) from ⟨le_of_lt hx,le_of_lt hy⟩)
  exact ⟨z,hz⟩

variable {α : Type} {l : Filter α} {P R : α → ℝ}

/-- A point near either endpoint is allowed. Only internal cuts are used. -/
lemma grid {ε : ℝ} (he : 0 < ε)
    (hp : ∀ᶠ n in l, P n ≤ 1) (hr : ∀ᶠ n in l, 0 ≤ R n)
    (h : ∀ x y : ℝ, x < y → ∀ᶠ n in l, Φ y ≤ P n → Φ x < R n) :
    ∀ᶠ n in l, P n - R n < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (3/ε)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  have h3 : 3 < N*ε := (div_lt_iff₀ he).mp hN
  let a (k : ℕ) := ((k:ℝ)+1)/N
  let b (k : ℕ) := ((k:ℝ)+2)/N
  have hh : ∀ᶠ n in l, ∀ k ∈ Finset.range N, b k < 1 → b k ≤ P n → a k < R n := by
    apply (Finset.range N).eventually_all.mpr
    intro k _
    by_cases hb : b k < 1
    · have h₁ : 0 < a k := by unfold a; positivity
      have h₂ : a k < b k := div_lt_div_of_pos_right (by linarith) hn
      obtain ⟨x,hx⟩ := onto ⟨h₁,h₂.trans hb⟩
      obtain ⟨y,hy⟩ := onto ⟨h₁.trans h₂,hb⟩
      have hxy : x < y := strict.lt_iff_lt.mp (by rwa [hx,hy])
      filter_upwards [h x y hxy] with n hu _ hv
      rw [hx,hy] at hu
      exact hu hv
    exact Eventually.of_forall fun _ hf => (hb hf).elim
  filter_upwards [hp,hr,hh] with n hp hr hh
  by_contra! h'
  let k := ⌊R n * N⌋₊
  have hk : (k:ℝ) ≤ R n * N := Nat.floor_le (by positivity)
  have hk' : R n * N < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : R n < a k := (lt_div_iff₀ hn).mpr hk'
  have hhigh : b k < P n := by
    apply (div_lt_iff₀ hn).mpr
    linarith [mul_le_mul_of_nonneg_left h' hn.le]
  have hlt : k < N := by
    have h : b k < 1 := hhigh.trans_le hp
    have hh' := (div_lt_iff₀ hn).mp h
    exact_mod_cast (show (k:ℝ) < N by linarith)
  exact (hh k (Finset.mem_range.mpr hlt) (hhigh.trans_le hp) hhigh.le).not_ge hlow.le

theorem merge (hp : ∀ᶠ n in l, P n ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ᶠ n in l, R n ∈ Set.Icc (0:ℝ) 1)
    (h₁ : ∀ x y : ℝ, x < y → ∀ᶠ n in l, Φ y ≤ P n → Φ x < R n)
    (h₂ : ∀ x y : ℝ, x < y → ∀ᶠ n in l, P n ≤ Φ x → R n < Φ y) :
    Tendsto (fun n => P n - R n) l (𝓝 0) := by
  have h₃ : ∀ x y : ℝ, x < y → ∀ᶠ n in l, Φ y ≤ R n → Φ x < P n := by
    intro x y hxy
    obtain ⟨s,hs,ht⟩ := exists_between hxy
    obtain ⟨t,hu,hv⟩ := exists_between ht
    filter_upwards [h₂ s t hu] with n h h'
    by_contra! h''
    exact (h (h''.trans (strict.monotone hs.le))).not_ge ((strict.monotone hv.le).trans h')
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [grid he (hp.mono fun _ h => h.2) (hr.mono fun _ h => h.1) h₁,
    grid he (hr.mono fun _ h => h.2) (hp.mono fun _ h => h.1) h₃] with n h h'
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith,h⟩
end Covers.Gauss
