import Covering.Central

/-! At a point mass the left side can have a different scale.
Even an arbitrarily slowly diverging deficit in log demand suffices. -/
open Filter Topology Real Finset
noncomputable section
namespace Covers.Product
open Gauss Law

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J] (G : J → Finset W)

lemma minus_zero : sMinus G = 0 ↔
    ∃ g, proper G g ∧ mProfile G g = peak G ∧ ∀ j, logMultiplicity G g j = peak G := by
  rw [sMinus, sqrt_eq_zero (frontVar_nn ..)]
  constructor
  · intro h
    obtain ⟨hg,hm,_⟩ := extreme_spec G (-1)
    exact ⟨_,hg,hm,fun j => ((zero_iff G _).mp h j).trans hm⟩
  rintro ⟨g,hg,hm,h⟩
  have hv := (zero_iff G g).mpr fun j => (h j).trans hm.symm
  have he := (extreme_spec G (-1)).2.2 _ hg hm
  norm_num [orient, hv] at he
  exact le_antisymm he (frontVar_nn ..)

lemma plus_zero : sPlus G = 0 ↔
    ∀ g, proper G g → mProfile G g = peak G → ∀ j, logMultiplicity G g j = peak G := by
  rw [sPlus, sqrt_eq_zero (frontVar_nn ..)]
  constructor
  · intro h g hg hm j
    have he := (extreme_spec G 1).2.2 g hg hm
    simp [orient,h] at he
    exact ((zero_iff G g).mp (le_antisymm he (vProfile_nn G g)) j).trans hm
  intro h
  obtain ⟨hg,hm,_⟩ := extreme_spec G 1
  exact (zero_iff G _).mpr fun j => (h _ hg hm j).trans hm.symm

variable (inj : Function.Injective G) {r : ℕ} (rank : ∀ j, (G j).card = r)
include inj rank

theorem flat_upper (h0 : sMinus G = 0) (d t : ℕ)
    (ht : 1 ≤ t) (hs : t ≤ Fintype.card J ^ d) :
    efficiency (factors G d) (d*r) t ≤ exp (log t - d*peak G) := by
  obtain ⟨g,hg,_,he⟩ := (minus_zero G).mp h0
  let f : Fin d → W → W := fun _ => g
  have h : uniform (factors G d) (d*r) := by
    simpa using uniform_sum (factors G d) (fun _ => r) (fun _ j => rank j)
  have hs' : t ≤ Fintype.card (Fin d → J) := by simpa [Fintype.card_fun] using hs
  apply (eff_upper (factors G d) (fun _ => inj) h ht hs' f (fun _ => hg)).trans
  apply Law.le
  intro w
  apply (min_le_right ..).trans
  have hp : logMass (factors G d) f w = d*peak G := by
    change ∑ i, logMultiplicity G g (w i) = _
    simp [he]
  rw [hp]

variable (t : ℕ → ℕ) (ht : ∀ d, 0 < d → 1 ≤ t d ∧ t d ≤ Fintype.card J ^ d)
include ht

theorem flat_divergence (h0 : sMinus G = 0) (h : Tendsto (gapLog G t) atTop atBot) :
    Tendsto (relative G r t) atTop atTop := by
  apply (flip_zero G inj rank t ht).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_atBot.comp h) ?_ ?_
  · exact (power_mem G inj rank t ht).mono fun _ hh => hh.1.le
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact flat_upper G inj rank h0 d _ (ht d hd).1 (ht d hd).2

theorem right_limit (hp : 0 < sPlus G) {x : ℝ} (hx : 0 < x)
    (hy : Tendsto (drift G t) atTop (𝓝 x)) :
    Tendsto (relative G r t) atTop (𝓝 (Φ (x/sPlus G))⁻¹) := by
  have hv : 0 ≤ sMinus G := sqrt_nonneg _
  apply (flip G (mem _).1.ne').mp
  apply single_limit G inj rank t ht ⟨(mem _).1.le,(mem _).2.le⟩ hy
  · intro z hz
    have h := strict.lt_iff_lt.mp hz
    rw [sd,if_pos ((div_pos hx hp).trans h).le]
    exact (div_lt_iff₀ hp).mp h
  intro z hz
  have h := strict.lt_iff_lt.mp hz
  unfold sd
  split
  · exact (lt_div_iff₀ hp).mp h
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge (by assumption)) hv).trans_lt hx

theorem flat_sharp_right (h0 : sPlus G = 0) {x : ℝ} (hx : 0 < x)
    (hy : Tendsto (drift G t) atTop (𝓝 x)) : Tendsto (relative G r t) atTop (𝓝 1) := by
  have he : sMinus G = 0 := le_antisymm ((s_order G).trans_eq h0) (sqrt_nonneg _)
  suffices h : Tendsto (powerEff G r t) atTop (𝓝 1) from by
    simpa using (flip G one_ne_zero).mp h
  apply single_limit G inj rank t ht ⟨zero_le_one,le_rfl⟩ hy
  · exact fun z hz => ((mem z).2.not_ge hz.le).elim
  intro z _
  simpa [sd,h0,he] using hx

end Covers.Product
