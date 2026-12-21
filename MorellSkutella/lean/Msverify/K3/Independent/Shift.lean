/- Extend a strict integral test to references with a different balance.
   Inspired by §3.3 of the independent audit. See Shift.md. -/
import Msverify.K3.Core.NearSupply
import Msverify.K3.Independent.FiniteExact

namespace Msverify.K3.Shift

open Finset Game

variable {k : ℕ} {V A : Type} [Fintype V] [Fintype A]
  [DecidableEq V] [DecidableEq A] {u v : A → V}
  {s : V} {l : Fin k → V} {d : Fin k → ℕ} {R : ℕ}

omit [Fintype V] in
theorem cast_balance (s : V) (l : Fin k → V) (d : Fin k → ℕ) (y : V) :
    (intMultiflowBalance s l (fun i => (d i : ℤ)) y : ℝ) =
      multiflowBalance s l (fun i => (d i : ℝ)) y := by
  simp only [intMultiflowBalance, multiflowBalance, Int.cast_sum, endpointBalance,
    realEndpointBalance, Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero]

theorem retain {a b : ℤ} {x : ℝ} (ha : ⌊x⌋ ≤ a) (hb : a ≤ ⌈x⌉)
    (he : |(b : ℝ) - a| < (R : ℝ)) : |(b : ℝ) - x| < (R : ℝ) := by
  have h : |b - a| < (R : ℤ) := by exact_mod_cast he
  have h1 : |(b : ℝ) - a| + 1 ≤ (R : ℝ) := by
    exact_mod_cast (show |b - a| + 1 ≤ (R : ℤ) by omega)
  have lower : (⌊x⌋ : ℝ) ≤ a := by exact_mod_cast ha
  have upper : (a : ℝ) ≤ ⌈x⌉ := by exact_mod_cast hb
  rw [abs_lt]
  constructor <;> linarith [Int.lt_floor_add_one x, Int.ceil_lt_add_one x,
    le_abs_self ((b : ℝ)-a), neg_le_abs ((b : ℝ)-a)]

/-- A strict test for an integer vector still controls error relative to z,
even without equality between the reference and target balances. -/
theorem reference (good : Strict d R) (dag : IsRankedDAG u v) (hne : ∀ i, l i ≠ s)
    {z : A → ℝ} (hz : ∀ a, 0 ≤ z a)
    (near : ∀ S : Finset V, ∑ y ∈ S, multiflowBalance s l (fun i => (d i : ℝ)) y <
      ∑ y ∈ S, div u v z y + (1 : ℝ)) :
    ∃ r : Routing u v s l, (∀ i, Omit.Supported z (r i)) ∧ ∀ a,
      |routingLoad u v (fun i => (d i : ℝ)) r a - z a| < (R : ℝ) := by
  let b := intMultiflowBalance s l (fun i => (d i : ℤ))
  obtain ⟨N,box,bal⟩ := Caps.near z b (intMultiflowBalance_sum ..) (by
    intro S
    simpa only [Int.cast_sum, b, cast_balance] using near S)
  have f : FractionalMultiflow u v s l (fun i => 1 * (d i : ℝ))
      (fun a => (N a : ℝ)) := by
    refine ⟨fun a => ?_,fun y => ?_⟩
    · change 0 ≤ (N a : ℝ)
      exact_mod_cast (Int.floor_nonneg.mpr (hz a)).trans (box a).1
    simp only [one_mul, div_intCast, bal, b, cast_balance]
  obtain ⟨t,hc⟩ := labeling d
  obtain ⟨r,hs,he⟩ := route hc (necessary hc good) dag hne (show (0:ℝ)<1 by norm_num) f
  simp only [one_mul] at he
  refine ⟨r,fun i a ha => ?_,fun a => ?_⟩
  · have hpos := hs i a ha
    by_contra! h
    have hi := (box a).2
    rw [h.antisymm (hz a),Int.ceil_zero] at hi
    exact hpos.not_ge (show (N a : ℝ) ≤ 0 by exact_mod_cast hi)
  have eq := cast_intRoutingLoad u v (fun i => (d i : ℤ)) r a
  simp only [Int.cast_natCast] at eq
  rw [← eq]
  exact retain (box a).1 (box a).2 (by rw [eq]; exact he a)

/-- The signed error on each subset is less than one in magnitude. -/
def Close (w : Fin k → ℝ) (d : Fin k → ℕ) : Prop :=
  ∀ T : Finset (Fin k), |∑ i ∈ T, (w i - (d i : ℝ))| < 1

theorem balance {w : Fin k → ℝ} (h : Close w d) (s : V) (l : Fin k → V)
    (S : Finset V) :
    ∑ y ∈ S, multiflowBalance s l (fun i => (d i : ℝ)) y <
      ∑ y ∈ S, multiflowBalance s l w y + (1 : ℝ) := by
  simp only [multiflowBalance]
  rw [sum_comm, sum_comm (s := S) (t := univ)]
  simp_rw [sum_realEndpointBalance]
  by_cases hs : s ∈ S
  · have lo := (abs_lt.mp (h (univ.filter (fun i => l i ∉ S)))).1
    rw [sum_filter] at lo
    have eq : (∑ i, if l i ∉ S then w i - (d i : ℝ) else 0) =
        (∑ i, (w i - if l i ∈ S then w i else 0)) -
        (∑ i, ((d i : ℝ) - if l i ∈ S then (d i : ℝ) else 0)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : l i ∈ S <;> simp [h]
    simp only [if_pos hs]
    linarith
  · have hi := (abs_lt.mp (h (univ.filter (fun i => l i ∈ S)))).2
    rw [sum_filter] at hi
    have eq : (∑ i, if l i ∈ S then w i - (d i : ℝ) else 0) =
        (∑ i, ((0:ℝ) - if l i ∈ S then (d i : ℝ) else 0)) -
        (∑ i, ((0:ℝ) - if l i ∈ S then w i else 0)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : l i ∈ S <;> simp [h, sub_eq_add_neg, add_comm]
    simp only [if_neg hs]
    linarith

theorem nearby {w : Fin k → ℝ} (good : Strict d R)
    (dag : IsRankedDAG u v) (hne : ∀ i, l i ≠ s) {z : A → ℝ}
    (f : FractionalMultiflow u v s l w z) (close : Close w d) :
    ∃ r : Routing u v s l, (∀ i, Omit.Supported z (r i)) ∧ ∀ a,
      |routingLoad u v (fun i => (d i : ℝ)) r a - z a| < (R : ℝ) := by
  apply reference good dag hne f.1
  intro S
  simp_rw [f.2]
  exact balance close s l S

end Msverify.K3.Shift
