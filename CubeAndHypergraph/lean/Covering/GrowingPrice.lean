import Covering.RareLimit

/-! Sharpness throughout the quadratic scale for growing alphabets,
and the d log d threshold for q log d at least d. -/
open Real Filter Topology
noncomputable section
namespace Cube.Rare
open Compress
variable {d l q n t : ℕ} {τ : ℝ}

lemma fast_threshold (hq : 2 ≤ q) (hd : 2 ≤ d) (h : (d:ℝ) ≤ q*log d) (l : ℕ) :
    threshold q d l ≤ 2*((d:ℝ)*log d) := by
  have dp := log_pos (by exact_mod_cast (show 1 < d by omega) : (1:ℝ) < d)
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  unfold threshold base
  split
  · have he : (d:ℝ)^2/q ≤ d*log d := by
      rw [div_le_iff₀ qp]
      linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]
    linarith
  have hl : ((d-l:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d l
  nlinarith

theorem fast_limit (q n d l t : ℕ → ℕ)
    (h : ∀ᶠ i in atTop, 2 ≤ q i ∧ l i < d i ∧ d i ≤ n i ∧
        0 < t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop)
    (hq : ∀ᶠ i in atTop, (d i:ℝ) ≤ q i*log (d i))
    (ht : Tendsto (fun i => (t i:ℝ) / ((d i:ℝ)*log (d i))) atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  apply uniform_limit q n d l t h hd
  apply tendsto_atTop_mono' atTop _ (ht.atTop_mul_const (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h,hq,hd.eventually_ge_atTop 2] with i hi hqi hdi
  have dp := log_pos (by exact_mod_cast (show 1 < d i by omega) : (1:ℝ) < d i)
  have hp := threshold_pos hi.1 hi.2.1
  have h0 : 0 < d i := by omega
  change _ / _ * _ ≤ _ / _
  rw [div_mul_div_comm]
  rw [mul_one,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_left (fast_threshold hi.1 hdi hqi (l i))
    (Nat.cast_nonneg (α:=ℝ) (t i))]

lemma growth_identity (hq : 2 ≤ q) (hd : 1 ≤ d) (hl : l ≤ 1) :
    threshold q d l = (1/(q:ℝ) + log d/d)*d^2 := by
  have dp : 0 < d := by omega
  have qp : 0 < q := by omega
  rw [threshold,if_pos hl,base]
  field_simp

theorem growing (q n d l t : ℕ → ℕ) (hτ : 0 < τ)
    (h : ∀ᶠ i in atTop, l i ≤ 1 ∧ d i ≤ n i ∧
        τ*(d i:ℝ)^2 ≤ t i ∧ t i ≤ number (q i) (d i) (l i))
    (hd : Tendsto d atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => 1/(q i:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hq
  have h2 : Tendsto (fun i => log (d i)/(d i:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hs := h.and ((hd.eventually_ge_atTop 2).and (hq.eventually_ge_atTop 2))
  apply uniform_limit q n d l t _ hd
  · rw [tendsto_atTop]
    intro M
    have hx := (h1.add h2).const_mul M
    rw [zero_add,mul_zero] at hx
    filter_upwards [hs,hx.eventually_lt_const hτ] with i hi he
    obtain ⟨⟨hl,_,ht,_⟩,hd',hq'⟩ := hi
    rw [le_div_iff₀ (threshold_pos hq' (by omega)),growth_identity hq' (by omega) hl,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he.le (sq_nonneg _)).trans ht
  filter_upwards [hs] with i hi
  obtain ⟨⟨hl,hn,ht,hu⟩,hd',hq'⟩ := hi
  have hp : 0 < d i := by omega
  have ht' : (0:ℝ) < t i := lt_of_lt_of_le (by positivity) ht
  exact ⟨hq',by omega,hn,Nat.cast_pos.mp ht',hu⟩

theorem quadratic_floor (q n d l : ℕ → ℕ) (hτ : 0 < τ)
    (h : ∀ᶠ i in atTop, l i ≤ 1 ∧ d i ≤ n i)
    (hd : Tendsto d atTop atTop) (hq : Tendsto q atTop atTop) :
    let t := fun i => ⌊τ*(d i:ℝ)^2⌋₊
    (∀ᶠ i in atTop, 0 < t i ∧ t i ≤ number (q i) (d i) (l i)) ∧
    Tendsto (fun i => quotient (q i) (n i) (d i) (l i) (t i)) atTop (𝓝 1) := by
  intro t
  have hd' : Tendsto (fun i => (d i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have he : ∀ᶠ i in atTop, l i ≤ 1 ∧ d i ≤ n i ∧
      τ/2*(d i:ℝ)^2 ≤ t i ∧ 0 < t i ∧ t i ≤ number (q i) (d i) (l i) := by
    filter_upwards [h,hd.eventually_ge_atTop (16*64),hq.eventually_ge_atTop 2,
      hd'.eventually_ge_atTop τ,hd'.eventually_ge_atTop (2/τ)] with i hi hdi hqi hti hti'
    have hp : (1:ℝ) ≤ d i := by exact_mod_cast (show 1 ≤ d i by omega)
    have h2 : 2 ≤ (d i:ℝ)^2*τ := (div_le_iff₀ hτ).mp
      (hti'.trans (le_self_pow₀ hp (by decide : 2 ≠ 0)))
    have h3 : τ/2*(d i:ℝ)^2 ≤ t i := by
      unfold t
      linarith only [h2,Nat.lt_floor_add_one (τ*(d i:ℝ)^2)]
    have h4 : (1:ℝ) ≤ t i := by linarith only [h2,h3]
    have h5 : (t i:ℝ) ≤ (d i:ℝ)^3 := by
      apply (Nat.floor_le (by positivity)).trans
      rw [pow_succ' (d i:ℝ) 2]
      exact mul_le_mul_of_nonneg_right hti (sq_nonneg _)
    refine ⟨hi.1,hi.2,h3,by exact_mod_cast h4,?_⟩
    apply (spare (by decide) hdi hi.1 (show t i ≤ d i^3 by exact_mod_cast h5)).trans
    exact (Nat.pow_le_pow_left hqi _).trans (Nat.le_mul_of_pos_left _
      (Nat.choose_pos (by omega)))
  exact ⟨he.mono fun _ hi => hi.2.2.2,growing q n d l t (half_pos hτ)
    (he.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.2⟩) hd hq⟩

end Cube.Rare
