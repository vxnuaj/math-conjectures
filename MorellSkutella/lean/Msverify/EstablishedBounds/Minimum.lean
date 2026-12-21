/-
The minimum in Corollary D' over all positive multipliers, and the
aggregate version of residual riding. See Minimum.md.
-/
import Msverify.EstablishedBounds.Aggregate

namespace Msverify.EstablishedBounds

open ExternalInputs

noncomputable def excess (u v : ℝ) (q : ℕ) : ℝ :=
  u + v - ((q : ℝ) + 1) * min v (u / q)

theorem excess_left {u v : ℝ} {q : ℕ} (hq : 1 ≤ q) (h : (q : ℝ) * v ≤ u) :
    excess u v q = u - q * v := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hv : v ≤ u / q := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  unfold excess
  rw [min_eq_left hv]
  ring

theorem excess_right {u v : ℝ} {q : ℕ} (hq : 1 ≤ q) (h : u ≤ (q : ℝ) * v) :
    excess u v q = v - u / q := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hv : u / q ≤ v := (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  unfold excess
  rw [min_eq_right hv]
  field_simp
  ring

/-- The best multiplier is attained at the floor or the next integer.
The threshold case where the two errors agree is included. -/
theorem best_excess (u v : ℝ) (hv : 0 < v) (huv : v ≤ u) :
    let m := ⌊u / v⌋₊
    ∃ q : ℕ, (q = m ∨ q = m+1) ∧ 1 ≤ q ∧
      (∀ j : ℕ, 1 ≤ j → excess u v q ≤ excess u v j) ∧
      excess u v q ≤ v / ((m : ℝ) + 2) ∧ v / ((m : ℝ) + 2) ≤ v / 3 := by
  let m := ⌊u / v⌋₊
  have hu : 0 < u := hv.trans_le huv
  have hm : 1 ≤ m := Nat.le_floor (by
    push_cast
    exact (one_le_div hv).mpr huv)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : (m : ℝ) * v ≤ u := (le_div_iff₀ hv).mp (Nat.floor_le (by positivity))
  have hr : u ≤ ((m+1 : ℕ) : ℝ) * v := by
    push_cast
    exact ((div_lt_iff₀ hv).mp (Nat.lt_floor_add_one (u / v))).le
  have hm' : 1 ≤ m+1 := by omega
  have e₁ := excess_left hm hl
  have e₂ := excess_right hm' hr
  have sum : excess u v m + ((m : ℝ)+1) * excess u v (m+1) = v := by
    rw [e₁, e₂]
    push_cast
    field_simp
    ring
  obtain ⟨q,hq,hlo,hhi⟩ :
      ∃ q : ℕ, (q = m ∨ q = m+1) ∧ excess u v q ≤ excess u v m ∧
        excess u v q ≤ excess u v (m+1) := by
    rcases le_total (excess u v m) (excess u v (m+1)) with h | h
    · exact ⟨m, Or.inl rfl, le_rfl, h⟩
    · exact ⟨m+1, Or.inr rfl, h, le_rfl⟩
  refine ⟨q, hq, by omega, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjm : j ≤ m
    · have le : (j : ℝ) * v ≤ m * v :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) hv.le
      apply hlo.trans
      rw [e₁, excess_left hj (le.trans hl)]
      exact sub_le_sub_left le _
    · have le : ((m+1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
      apply hhi.trans
      rw [e₂, excess_right hj (hr.trans (mul_le_mul_of_nonneg_right le hv.le))]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hu.le (by positivity) le) _
  · apply (le_div_iff₀ (by positivity : 0 < (m : ℝ)+2)).mpr
    linarith [mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ (m : ℝ)+1)]
  · exact div_le_div_of_nonneg_left hv.le (by norm_num) (by linarith)

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V) {k : ℕ} {s : V}

theorem arbitraryChain {t : Fin (k+1) → V} {d e : Fin (k+1) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hx : FractionalMultiflow tail head s t d x)
    (he : ∀ i, e i ≤ d i) (hc : PositiveDivisibilityChain e) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
      e 0 + ∑ i, (d i - e i) := by
  apply transfer tail head hdag ht hd hx
  exact fun g hg => graphResidualRiding tail head s t d e g hdag hd hg he hc

theorem three_best {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hs : Antitone d) (hx : FractionalMultiflow tail head s t d x) :
    ∃ q : ℕ, 1 ≤ q ∧
      (∀ j : ℕ, 1 ≤ j → excess (d 1) (d 2) q ≤ excess (d 1) (d 2) j) ∧
      excess (d 1) (d 2) q ≤ d 2 / ((⌊d 1 / d 2⌋₊ : ℝ) + 2) ∧
      d 2 / ((⌊d 1 / d 2⌋₊ : ℝ) + 2) ≤ d 2 / 3 ∧
      ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤
        d 0 + excess (d 1) (d 2) q := by
  obtain ⟨q, _, hq, hmin, hb, hc⟩ :=
    best_excess (d 1) (d 2) (hd 2) (hs (by decide : (1 : Fin 3) ≤ 2))
  exact ⟨q, hq, hmin, hb, hc, three_multiplier tail head hdag ht hd hs hx q hq⟩

end Msverify.EstablishedBounds
