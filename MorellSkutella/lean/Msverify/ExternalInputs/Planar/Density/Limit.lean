/- Weak discrepancy bounds pass to limits on the same finite graph. -/
import Msverify.Question

namespace Msverify.Planar.Density

open Finset Filter Topology

variable {V A : Type*} {k : ℕ} [NeZero k] [Fintype A] [DecidableEq A]
variable {tail head : A → V} {s : V} {t : Fin k → V}
variable {d : Fin k → ℝ} {x : A → ℝ}

/-- Along positive rescalings of good instances, find one routing and
one index supplying a valid bound at arbitrarily large indices.
The index need not be known to maximize the limiting demand. -/
theorem good_limit (b : ℕ → Fin k → ℝ) (z : ℕ → A → ℝ) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n)
    (hb : ∀ i, Tendsto (fun n => b n i / c n) atTop (𝓝 (d i)))
    (hz : ∀ a, Tendsto (fun n => z n a / c n) atTop (𝓝 (x a)))
    (h : ∀ n, C1.Good tail head s t (b n) (z n)) :
    C1.Good tail head s t d x := by
  classical
  have all : ∀ n, ∃ p : Routing tail head s t, ∃ i : Fin k, ∀ a,
      z n a - b n i ≤ routingLoad tail head (b n) p a ∧
      routingLoad tail head (b n) p a ≤ z n a + b n i := by
    intro n
    obtain ⟨p, hp⟩ := h n
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (b n)
    change C1.largest (b n) = b n i at hi
    exact ⟨p, i, fun a => by rw [← hi]; exact hp a⟩
  obtain ⟨p, hp⟩ := frequently_exists.mp
    (show ∃ᶠ n in atTop, ∃ p : Routing tail head s t, ∃ i : Fin k, ∀ a,
       z n a - b n i ≤ routingLoad tail head (b n) p a ∧
       routingLoad tail head (b n) p a ≤ z n a + b n i from
      (Eventually.of_forall all).frequently)
  obtain ⟨i, hi⟩ := frequently_exists.mp hp
  have hle : d i ≤ C1.largest d := le_sup' d (mem_univ i)
  refine ⟨p, fun a => ?_⟩
  have hl : Tendsto (fun n => routingLoad tail head (b n) p a / c n)
      atTop (𝓝 (routingLoad tail head d p a)) := by
    unfold routingLoad
    simp_rw [sum_div, ← div_mul_eq_mul_div]
    exact tendsto_finsetSum _ (fun j _ => (hb j).mul_const _)
  constructor
  · refine (sub_le_sub_left hle _).trans
      (le_of_tendsto_of_tendsto_of_frequently ((hz a).sub (hb i)) hl ?_)
    exact hi.mono fun n hn => by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (hn a).1 (hc n).le
  · refine le_trans (le_of_tendsto_of_tendsto_of_frequently hl ((hz a).add (hb i)) ?_)
      (add_le_add_right hle _)
    exact hi.mono fun n hn => by
      rw [← add_div]; exact div_le_div_of_nonneg_right (hn a).2 (hc n).le

/-- Use `n + 1` so even the first term has strictly positive scale. -/
noncomputable def count (n : ℕ) (w : ℝ) : ℤ := ⌈(n + 1 : ℝ) * w⌉

theorem count_limit (w : ℝ) :
    Tendsto (fun n : ℕ => (count n w : ℝ) / (n + 1 : ℝ)) atTop (𝓝 w) := by
  have upper : Tendsto (fun n : ℕ => w + 1 / (n + 1 : ℝ)) atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · intro n
    have hc : 0 < (n + 1 : ℝ) := by positivity
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact Int.le_ceil _
  · intro n
    have hc : 0 < (n + 1 : ℝ) := by positivity
    apply (div_le_iff₀ hc).mpr
    rw [add_mul, div_mul_cancel₀ _ hc.ne', mul_comm w]
    exact (Int.ceil_lt_add_one _).le

end Msverify.Planar.Density
