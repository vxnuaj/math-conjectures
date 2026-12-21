import EvenKhintchine.NormalizeOdd
import EvenKhintchine.Periodic
import EvenKhintchine.Boundary
import EvenKhintchine.Regions
import EvenKhintchine.Three
import EvenKhintchine.Localization
import EvenKhintchine.EntropyFour
import EvenKhintchine.Crossing
import EvenKhintchine.Endpoint
import EvenKhintchine.Four
import EvenKhintchine.Residual
import EvenKhintchine.Binomial
import EvenKhintchine.Wave
import EvenKhintchine.Envelope

import EvenKhintchine.Scalar

/-! Unconditional fixed-length Khintchine theorems and endpoint consequences. -/
noncomputable section
namespace EK
open MeasureTheory

theorem stability_of_comparisons {n : ℕ} {p : ℝ} (hn : 6 ≤ n) (he : Even n)
    (hp : 2 < p) (hq : p < 3) (cmp : Scalar n p) :
    Stability n p :=
  transfer_max (by omega) he hp (scale_law hp hq)
    ⟨fun _ h => gap_int (scale_law hp hq) (by omega) (by linarith),
     fun _ _ h k => wave_distance (scale_law hp hq) (by linarith) (by linarith),
     cmp.single, cmp.pair⟩ (good_max (by omega) hp hq (envelope hp hq))

theorem even_of_inputs
    (cmp : ∀ n : ℕ, 6 ≤ n → Even n → ∀ p : ℝ, 2 < p → p < 3 → Scalar n p) :
    EvenClaim := by
  intro n hn he p hp hq
  have hc : n = 2 ∨ n = 4 ∨ 6 ≤ n := by
    obtain ⟨m,hm⟩ := he
    omega
  rcases hc with rfl|rfl|h
  · exact sharp_two p hp
  · exact sharp_four p hp (by linarith)
  · exact sharp_of_stability hp (stability_of_comparisons h he hp hq
      (cmp n h he p hp hq))

theorem log_of_stability {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℝ, 2 < p → p < 3 → Stability n p) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a + defect a/10000 ≤ entropy (flat n) :=
  endpoint (ha.trans (flat_unit hn).symm) _ (fun p hp hq => h p hp hq a ha)

theorem log_of_sharp {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℝ, 2 < p → p < 3 → Sharp n p) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a ≤ entropy (flat n) := by
  simpa using endpoint (ha.trans (flat_unit hn).symm) 0 (fun p hp hq => by
    simpa using (h p hp hq a ha).1)

theorem log_two (a : Fin 2 → ℝ) (ha : ∑ i, a i^2 = 1) : entropy a ≤ entropy (flat 2) :=
  log_of_sharp (by decide) (fun p hp _ => sharp_two p hp) a ha

/-- Theorem 1, stability part. -/
theorem stability {n : ℕ} {p : ℝ} (hn : 6 ≤ n) (he : Even n)
    (hp : 2 < p) (hq : p < 3) : Stability n p :=
  stability_of_comparisons hn he hp hq (scalar hn hp hq)

/-- Theorem 1, including uniqueness up to coordinate signs. -/
theorem even : EvenClaim :=
  even_of_inputs fun _ hn _ _ hp hq => scalar hn hp hq

/-- The sharp comparison, with the value expanded as a binomial sum. -/
theorem upper {n : ℕ} {p : ℝ} (hn : 0 < n) (he : Even n)
    (hp : 2 < p) (hq : p < 3) (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    let M := (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * countTerm n p k) / 2^n
    moment a p ≤ M ∧ (moment a p = M ↔ IsFlat a) := by
  dsimp only
  rw [← binomial]
  exact even n hn he p hp hq a ha

/-- Corollary 2 for every positive even length. -/
theorem logarithmic {n : ℕ} (hn : 0 < n) (he : Even n)
    (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a + (if 6 ≤ n then defect a/10000 else 0) ≤ entropy (flat n) := by
  split_ifs with h
  · exact log_of_stability hn (fun _ hp hq => stability h he hp hq) a ha
  · rw [add_zero]
    exact log_of_sharp hn (even n hn he) a ha

theorem logarithmic_eq {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (a : Fin n → ℝ) (ha : ∑ i, a i^2 = 1) :
    entropy a = entropy (flat n) ↔ IsFlat a := by
  have h := logarithmic (by omega) he a ha
  rw [if_pos hn] at h
  constructor
  · intro h'
    rw [← defect_zero]
    have : 0 ≤ defect a := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · intro hf
    have hd := deriv_moment a
    rw [show moment a = moment (flat n) by funext p; exact flat_eq hf p] at hd
    exact hd.unique (deriv_moment _)
end EK

namespace EK.Transition
open Filter Topology

/-- The remaining odd proof obligations are analytic. The even stability
bound and the finite localization estimate are discharged here. -/
theorem odd_of_analytic_estimates (f : ℕ → ℝ → ℝ) (L B δ κ : ℝ)
    (hB : 0 < B) (hd : 0 < δ) (hk : 0 < κ)
    (ht : Tendsto (fun k => f k 3) atTop (𝓝 (Real.log 2)))
    (h : ∀ᶠ k in atTop, RatioBound k (f k) L)
    (hg : ∀ᶠ k : ℕ in atTop, ∀ p : ℝ, 2 < p → p < 3 → Estimates (2*k+2) p B δ κ) :
    UniformOdd := by
  refine uniform_of_estimates f L (coefficient B δ κ) (by unfold coefficient; positivity) ht h ?_
  filter_upwards [hg,eventually_ge_atTop 1] with k hkg h1
  intro p hp hq
  apply regions hp hB hd hk _ (hkg p hp hq)
  exact stability (by omega) ⟨k+2,by omega⟩ hp hq
end EK.Transition

namespace EK.Transition
variable {m : ℕ} {p : ℝ} {a : Fin (m+1) → ℝ}

theorem boundary (hm : 0 < m) (he : Even m) (hp : 2 < p) (hq : p < 3)
    (ha : ∑ i, a i^2 = 1) (hz : ∃ i, a i = 0) :
    moment a p ≤ moment (flat m) p ∧ (moment a p = moment (flat m) p ↔ IsPad a) := by
  obtain ⟨b,hb,heq,_,_,hf,_⟩ := delete_zero hm ha hz
  have ht := even m hm he p hp hq b hb
  exact ⟨by rw [heq];exact ht.1,fun h => hf (ht.2.mp (by rwa [← heq])),fun h => padded_eq h p⟩

theorem boundary_stability (hm : 6 ≤ m) (he : Even m) (hp : 2 < p) (hq : p < 3)
    (ha : ∑ i, a i^2 = 1) (hz : ∃ i, a i = 0) :
    moment a p + (p-2)*(boundaryDefect a/10000) ≤ moment (flat m) p := by
  obtain ⟨b,hb,heq,_,hd,_⟩ := delete_zero (by omega) ha hz
  rw [heq,hd]
  exact stability hm he hp hq b hb

theorem boundary_log (hm : 6 ≤ m) (he : Even m) (ha : ∑ i, a i^2 = 1) (hz : ∃ i, a i = 0) :
    entropy a + boundaryDefect a/10000 ≤ entropy (flat m) ∧
    (entropy a = entropy (flat m) ↔ IsPad a) := by
  obtain ⟨b,hb,_,heq,hd,hf,_⟩ := delete_zero (by omega) ha hz
  refine ⟨?_,?_,?_⟩
  · rw [heq,hd]
    exact log_of_stability (by omega) (fun _ hp hq => stability hm he hp hq) b hb
  · intro h
    rw [heq] at h
    exact hf ((logarithmic_eq hm he b hb).mp h)
  · intro h
    have hh := deriv_moment a
    rw [show moment a = moment (flat m) by funext p;exact padded_eq h p] at hh
    exact hh.unique (deriv_moment _)
end EK.Transition
