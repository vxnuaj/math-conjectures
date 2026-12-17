/-
# Structural.lean — Stage 2 / B12--B13

Exact finite counting proofs for the antichain and overlap propositions.
The statements are phrased for a finite route decomposition; graph
incomparability implies the displayed route-antichain premise immediately.
-/
import Msverify.EstablishedBounds.General

namespace Msverify.EstablishedBounds

variable {I A : Type*} [Fintype I] [Fintype A]
variable (Route : I → Type*) [∀ i, Fintype (Route i)]
variable (uses : ∀ i, Route i → A → Bool)

/-- Nonnegative, demand-valued (unnormalized) path-decomposition weights. -/
def RawRouteDecomposition
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ) : Prop :=
  (∀ i p, 0 ≤ weight i p) ∧
  ∀ i, ∑ p, weight i p = demand i

/-- Load induced by unnormalized route-decomposition weights. -/
def rawRouteLoad
    (weight : ∀ i, Route i → ℝ) (a : A) : ℝ :=
  ∑ i, ∑ p, weight i p * if uses i p a then 1 else 0

/-- Real number of coordinates of `S` used by one route. -/
def routeUseCount (S : Finset A) (i : I) (p : Route i) : ℝ :=
  ∑ a ∈ S, if uses i p a then 1 else 0

/-- The route-level consequence of pairwise arc incomparability. -/
def AtMostOneOnEveryRoute (S : Finset A) : Prop :=
  ∀ i p, routeUseCount Route uses S i p ≤ 1

/-- Exact route-family formulation of pairwise arc incomparability: no
route contains two distinct coordinates of `S`.  In B12, incomparability on all graph paths implies
this condition on the smaller family of source--terminal paths. -/
def PairwiseIncomparableOnRoutes (S : Finset A) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b →
    ∀ i p, ¬ (uses i p a = true ∧ uses i p b = true)

/-- Pairwise route incomparability implies the counting premise used by
the antichain estimate. -/
theorem atMostOne_of_pairwiseIncomparable
    (S : Finset A)
    (hpair : PairwiseIncomparableOnRoutes Route uses S) :
    AtMostOneOnEveryRoute Route uses S := by
  intro i p
  unfold routeUseCount
  by_cases hex : ∃ a ∈ S, uses i p a = true
  · obtain ⟨a, haS, hause⟩ := hex
    calc
      (∑ b ∈ S, if uses i p b then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp [hause]
        · intro b hbS hba
          have hab : a ≠ b := Ne.symm hba
          have hnot := hpair haS hbS hab i p
          have hbuse : uses i p b = false := by
            cases h : uses i p b
            · rfl
            · exact (hnot ⟨hause, h⟩).elim
          simp [hbuse]
        · exact fun ha => (ha haS).elim
      _ ≤ 1 := le_rfl
  · have hnone : ∀ a ∈ S, uses i p a = false := by
      intro a haS
      cases h : uses i p a
      · rfl
      · exact (hex ⟨a, haS, h⟩).elim
    calc
      (∑ a ∈ S, if uses i p a then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a haS
        simp [hnone a haS]
      _ ≤ 1 := by norm_num

/-- Sum of loads on a coordinate set, with the summations exchanged. -/
theorem sum_rawRouteLoad
    (weight : ∀ i, Route i → ℝ) (S : Finset A) :
    ∑ a ∈ S, rawRouteLoad Route uses weight a =
      ∑ i, ∑ p, weight i p * routeUseCount Route uses S i p := by
  classical
  unfold rawRouteLoad routeUseCount
  calc
    (∑ a ∈ S,
        ∑ i, ∑ p, weight i p *
          (if uses i p a then 1 else 0)) =
      ∑ i, ∑ a ∈ S,
        ∑ p, weight i p *
          (if uses i p a then 1 else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ p, ∑ a ∈ S,
        weight i p * (if uses i p a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ p,
        weight i p *
          ∑ a ∈ S, (if uses i p a then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]

/-- B12, non-strict counting core: an antichain carries at most the total
demand mass. -/
theorem antichain_load_sum_le
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (S : Finset A)
    (hdec : RawRouteDecomposition Route demand weight)
    (hanti : AtMostOneOnEveryRoute Route uses S) :
    ∑ a ∈ S, rawRouteLoad Route uses weight a ≤ ∑ i, demand i := by
  rw [sum_rawRouteLoad]
  calc
    (∑ i, ∑ p,
      weight i p * routeUseCount Route uses S i p) ≤
        ∑ i, ∑ p, weight i p := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro p _
      simpa using
        (mul_le_mul_of_nonneg_left (hanti i p) (hdec.1 i p))
    _ = ∑ i, demand i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hdec.2 i

/-- B12 / Proposition E, strict cardinality form. -/
theorem heavy_antichain_card_bound
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (S : Finset A) (c : ℝ)
    (hdec : RawRouteDecomposition Route demand weight)
    (hanti : AtMostOneOnEveryRoute Route uses S)
    (hI : (Finset.univ : Finset I).Nonempty)
    (hpositive : ∀ i, 0 < demand i)
    (hheavy : ∀ a ∈ S, c < rawRouteLoad Route uses weight a) :
    c * (S.card : ℝ) < ∑ i, demand i := by
  by_cases hS : S.Nonempty
  · have hstrict :
        c * (S.card : ℝ) <
          ∑ a ∈ S, rawRouteLoad Route uses weight a := by
      calc
        c * (S.card : ℝ) = ∑ _a ∈ S, c := by
          simp
          ring
        _ < ∑ a ∈ S, rawRouteLoad Route uses weight a :=
          Finset.sum_lt_sum_of_nonempty hS hheavy
    exact hstrict.trans_le
      (antichain_load_sum_le Route uses demand weight S hdec hanti)
  · have hsempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    exact Finset.sum_pos (fun i _ => hpositive i) hI

/-- B12 in its exact pairwise-incomparability formulation. -/
theorem heavy_pairwise_incomparable_card_bound
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (S : Finset A) (c : ℝ)
    (hdec : RawRouteDecomposition Route demand weight)
    (hpair : PairwiseIncomparableOnRoutes Route uses S)
    (hI : (Finset.univ : Finset I).Nonempty)
    (hpositive : ∀ i, 0 < demand i)
    (hheavy : ∀ a ∈ S, c < rawRouteLoad Route uses weight a) :
    c * (S.card : ℝ) < ∑ i, demand i :=
  heavy_antichain_card_bound Route uses demand weight S c hdec
    (atMostOne_of_pairwiseIncomparable Route uses S hpair)
    hI hpositive hheavy

/-- The ratio form quoted immediately after B12. -/
theorem heavy_pairwise_incomparable_ratio_bound
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (S : Finset A) (c : ℝ)
    (hdec : RawRouteDecomposition Route demand weight)
    (hpair : PairwiseIncomparableOnRoutes Route uses S)
    (hI : (Finset.univ : Finset I).Nonempty)
    (hpositive : ∀ i, 0 < demand i)
    (hc : 0 < c)
    (hheavy : ∀ a ∈ S, c < rawRouteLoad Route uses weight a) :
    (S.card : ℝ) < (∑ i, demand i) / c := by
  apply (lt_div_iff₀ hc).2
  simpa [mul_comm] using
    heavy_pairwise_incomparable_card_bound Route uses demand weight
      S c hdec hpair hI hpositive hheavy

/-- A route uses both specified coordinates. -/
def RouteUsesBoth (i : I) (p : Route i) (a b : A) : Prop :=
  uses i p a = true ∧ uses i p b = true

/-- If no route uses both coordinates, its two incidence indicators sum
to at most one. -/
theorem indicator_add_le_one_of_not_both
    (i : I) (p : Route i) (a b : A)
    (h : ¬ RouteUsesBoth Route uses i p a b) :
    (if uses i p a then (1 : ℝ) else 0) +
      (if uses i p b then 1 else 0) ≤ 1 := by
  cases ha : uses i p a <;> cases hb : uses i p b <;>
    simp_all [RouteUsesBoth]

/-- B13's contrapositive counting inequality. -/
theorem two_loads_le_total_of_no_overlap
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (a b : A)
    (hdec : RawRouteDecomposition Route demand weight)
    (hno : ∀ i p, 0 < weight i p →
      ¬ RouteUsesBoth Route uses i p a b) :
    rawRouteLoad Route uses weight a +
      rawRouteLoad Route uses weight b ≤ ∑ i, demand i := by
  unfold rawRouteLoad
  rw [← Finset.sum_add_distrib]
  calc
    (∑ i, (
      (∑ p, weight i p * (if uses i p a then 1 else 0)) +
      (∑ p, weight i p * (if uses i p b then 1 else 0)))) =
        ∑ i, ∑ p,
          weight i p *
            ((if uses i p a then 1 else 0) +
             (if uses i p b then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ i, ∑ p, weight i p := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro p _
      by_cases hpzero : weight i p = 0
      · simp [hpzero]
      · have hppos : 0 < weight i p :=
          lt_of_le_of_ne (hdec.1 i p) (Ne.symm hpzero)
        simpa using
          (mul_le_mul_of_nonneg_left
            (indicator_add_le_one_of_not_both Route uses i p a b
              (hno i p hppos))
            (hdec.1 i p))
    _ = ∑ i, demand i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hdec.2 i

/-- B13 / Proposition F: load sum above total mass forces one
positive-weight decomposition route to traverse both coordinates. -/
theorem overlap_of_load_sum_gt
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (a b : A)
    (hdec : RawRouteDecomposition Route demand weight)
    (hlarge :
      ∑ i, demand i <
        rawRouteLoad Route uses weight a +
          rawRouteLoad Route uses weight b) :
    ∃ i, ∃ p : Route i,
      0 < weight i p ∧ RouteUsesBoth Route uses i p a b := by
  by_contra hnone
  push Not at hnone
  have hno : ∀ i p, 0 < weight i p →
      ¬ RouteUsesBoth Route uses i p a b := by
    intro i p hp hboth
    exact hnone i p hp hboth
  exact (not_lt_of_ge
    (two_loads_le_total_of_no_overlap Route uses demand weight a b
      hdec hno)) hlarge

/-- B13's heavy-coordinate corollary: two coordinates whose individual
loads exceed half the total demand share a positive-weight route. -/
theorem heavy_half_pair_overlap
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (a b : A)
    (hdec : RawRouteDecomposition Route demand weight)
    (ha : (∑ i, demand i) / 2 <
      rawRouteLoad Route uses weight a)
    (hb : (∑ i, demand i) / 2 <
      rawRouteLoad Route uses weight b) :
    ∃ i, ∃ p : Route i,
      0 < weight i p ∧ RouteUsesBoth Route uses i p a b := by
  apply overlap_of_load_sum_gt Route uses demand weight a b hdec
  linarith

/-- The `k = 2`-style specialization used in the paper: whenever total
demand is at most `2*c`, any two arcs loaded above `c` lie on a common
positive-weight route.  Thus the `> dmax` set is pairwise comparable when
there are two commodities. -/
theorem heavy_pair_overlap_of_total_le_two_mul
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (a b : A) (c : ℝ)
    (hdec : RawRouteDecomposition Route demand weight)
    (htotal : ∑ i, demand i ≤ 2 * c)
    (ha : c < rawRouteLoad Route uses weight a)
    (hb : c < rawRouteLoad Route uses weight b) :
    ∃ i, ∃ p : Route i,
      0 < weight i p ∧ RouteUsesBoth Route uses i p a b := by
  apply overlap_of_load_sum_gt Route uses demand weight a b hdec
  linarith

end Msverify.EstablishedBounds
