/-
Morell–Skutella, Math. Programming 192 (2022), Theorem 4.
The input is an aggregate real flow on a finite ranked DAG.
For the proof, citations and correspondence with the paper see Chain.md.
-/
import Msverify.ExternalInputs.ChainInteger
import Msverify.ExternalInputs.ExternalInputs

namespace Msverify

open ExternalInputs

namespace Chain

/-- A positive divisibility chain is a common positive real factor times
a positive integer divisibility chain ending in one. -/
theorem grid {n : ℕ} {d : Fin (n + 1) → ℝ}
    (h : PositiveDivisibilityChain d) :
    ∃ m : Fin (n + 1) → ℤ, PositiveIntDivisibilityChain m ∧
      m (Fin.last n) = 1 ∧ ∀ i, d i = d (Fin.last n) * (m i : ℝ) := by
  have ht := h.1 (Fin.last n)
  have hi : ∀ i, ∃ z : ℤ, d i = d (Fin.last n) * (z : ℝ) := by
    intro i
    obtain ⟨z, hz⟩ := h.2 i (Fin.last n) (Fin.le_last i)
    exact ⟨z, hz.trans (mul_comm _ _)⟩
  choose m hm using hi
  refine ⟨m, ⟨?_, ?_⟩, ?_, hm⟩
  · intro i
    have hpos := h.1 i
    rw [hm i] at hpos
    exact_mod_cast (pos_of_mul_pos_right hpos ht.le)
  · intro i j hij
    obtain ⟨k, hk⟩ := h.2 i j hij
    refine ⟨k, ?_⟩
    have heq : (m i : ℝ) = (m j : ℝ) * k := by
      apply mul_left_cancel₀ ht.ne'
      rw [← mul_assoc, ← hm i, ← hm j]
      exact hk.trans (mul_comm _ _)
    exact_mod_cast heq
  · have h1 : (m (Fin.last n) : ℝ) = 1 := by
      apply mul_left_cancel₀ ht.ne'
      rw [← hm, mul_one]
    exact_mod_cast h1

theorem antitone {n : ℕ} {d : Fin (n + 1) → ℝ}
    (h : PositiveDivisibilityChain d) : Antitone d := by
  obtain ⟨m, hm, _, hgrid⟩ := grid h
  intro i j hij
  rw [hgrid j, hgrid i]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hm.antitone hij)) (h.1 _).le

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem scale_load
    {n : ℕ} {s : V} {t : Fin (n + 1) → V}
    {d : Fin (n + 1) → ℝ} {m : Fin (n + 1) → ℤ} {c : ℝ}
    (hd : ∀ i, d i = c * (m i : ℝ)) (r : Routing tail head s t) (a : A) :
    routingLoad tail head d r a = c * (intRoutingLoad tail head m r a : ℝ) := by
  unfold routingLoad intRoutingLoad
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd, Int.cast_mul, mul_assoc]

omit [Fintype V] [DecidableEq A] in
theorem scaled_div
    {n : ℕ} {s : V} {t : Fin (n + 1) → V}
    {d : Fin (n + 1) → ℝ} {m : Fin (n + 1) → ℤ}
    {c : ℝ} {x : A → ℝ}
    (hc : 0 < c) (hd : ∀ i, d i = c * (m i : ℝ))
    (hx : FractionalMultiflow tail head s t d x) (v : V) :
    div tail head (fun a => x a / c) v = (intMultiflowBalance s t m v : ℝ) := by
  have hdiv : div tail head (fun a => x a / c) v = div tail head x v / c := by
    unfold div
    rw [← Finset.sum_div, ← Finset.sum_div, sub_div]
  rw [hdiv, hx.2, div_eq_iff hc.ne']
  unfold multiflowBalance intMultiflowBalance
  rw [Int.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hd]
  unfold realEndpointBalance endpointBalance
  split_ifs <;> push_cast <;> ring

end Chain

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Morell–Skutella Proposition 2 in the original real units. -/
theorem morellSkutellaProp2
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveDivisibilityChain demand)
    (hx : FractionalMultiflow tail head s terminal demand x)
    (hgrid : ∀ a, RealDivides (demand (Fin.last n)) (x a)) :
    ∃ p : FiniteProbability (Routing tail head s terminal),
      p.IsBarycenter (fun r a => routingLoad tail head demand r a) x ∧
      ∀ r, 0 < p.weight r →
        ∀ a, |routingLoad tail head demand r a - x a| ≤ demand 0 - demand (Fin.last n) := by
  classical
  let c := demand (Fin.last n)
  have hc : 0 < c := hchain.1 _
  obtain ⟨m, hm, hone, hd⟩ := Chain.grid hchain
  have hxgrid : ∀ a, ∃ z : ℤ, x a = c * (z : ℝ) := by
    intro a
    obtain ⟨z, hz⟩ := hgrid a
    exact ⟨z, hz.trans (mul_comm _ _)⟩
  choose f hf using hxgrid
  have hflow : IntegralMultiflow tail head s terminal m f := by
    constructor
    · intro a
      have h := hx.1 a
      rw [hf] at h
      exact_mod_cast nonneg_of_mul_nonneg_right h hc
    · intro v
      have hscale : (fun a => x a / c) = fun a => (f a : ℝ) := by
        funext a
        rw [hf, mul_div_cancel_left₀ _ hc.ne']
      have h := Chain.scaled_div tail head hc hd hx v
      rw [hscale, div_intCast] at h
      exact_mod_cast h
  obtain ⟨p, hp, herr⟩ := Chain.normalized tail head hdag hterminal hm hone hflow
  refine ⟨p, ?_, ?_⟩
  · intro a
    simp only [Chain.scale_load tail head hd, FiniteProbability.expectation_const_mul]
    rw [hp a, hf]
  · intro r hr a
    have hi : |(intRoutingLoad tail head m r a : ℝ) - (f a : ℝ)| ≤ (m 0 : ℝ) - 1 := by
      exact_mod_cast herr r hr a
    rw [Chain.scale_load tail head hd, hf, hd 0]
    change |c * _ - c * _| ≤ c * _ - c
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    simpa [mul_sub] using mul_le_mul_of_nonneg_left hi hc.le

/-- The strict support bound follows from a strict floor/ceiling
rounding error at the first grid and a weak bound on later grids. -/
theorem morellSkutella4_strict
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveDivisibilityChain demand)
    (hx : FractionalMultiflow tail head s terminal demand x) :
    ∃ p : FiniteProbability (Routing tail head s terminal),
      p.IsBarycenter (fun r a => routingLoad tail head demand r a) x ∧
      ∀ r, 0 < p.weight r →
        ∀ a, |routingLoad tail head demand r a - x a| < demand 0 := by
  classical
  let c := demand (Fin.last n)
  have hc : 0 < c := hchain.1 _
  obtain ⟨m, hm, hone, hd⟩ := Chain.grid hchain
  let f := fun a => x a / c
  have hf : ∀ a, 0 ≤ f a := fun a => div_nonneg (hx.1 a) hc.le
  have hdiv := Chain.scaled_div tail head hc hd hx
  obtain ⟨P, hP⟩ := floorCeilFlow_convex_decomposition tail head hf hdiv
    (intMultiflowBalance_sum _ _ _)
  have hinner : ∀ g : IntegralBoxFlow tail head (fun a => ⌊f a⌋) (fun a => ⌈f a⌉)
        (intMultiflowBalance s terminal m),
      IntegerRoutingDecomposition tail head (s := s) terminal m g.value (m 0 - 1) :=
    fun g => Chain.normalized tail head hdag hterminal hm hone (Chain.box_multiflow tail head hf g)
  unfold IntegerRoutingDecomposition at hinner
  choose K hK hErr using hinner
  refine ⟨P.bind K, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_bind]
    simp only [Chain.scale_load tail head hd, FiniteProbability.expectation_const_mul]
    have hb : ∀ g, (K g).expectation (fun r => (intRoutingLoad tail head m r a : ℝ)) =
        (g.value a : ℝ) := fun g => hK g a
    simp_rw [hb]
    rw [hP a]
    change c * (x a / c) = x a
    field_simp
  · intro r hr a
    obtain ⟨g, _, hrg⟩ := P.exists_positive_of_bind_weight_pos K hr
    have hround := IntegralBoxFlow.floorCeil_error_lt_one tail head g a
    have hi : |(intRoutingLoad tail head m r a : ℝ) - (g.value a : ℝ)| ≤ (m 0 : ℝ) - 1 := by
      exact_mod_cast hErr g r hrg a
    have hs : |(intRoutingLoad tail head m r a : ℝ) - f a| < (m 0 : ℝ) := by
      have tri := abs_sub_le (intRoutingLoad tail head m r a : ℝ) (g.value a : ℝ) (f a)
      linarith
    have heq : c * f a = x a := by
      dsimp only [f]
      field_simp
    rw [Chain.scale_load tail head hd, hd 0, ← heq, ← mul_sub, abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left hs hc

/-- Morell–Skutella Theorem 4, weak two-sided bound on the support of
a single convex decomposition of the supplied aggregate flow. -/
theorem morellSkutella4
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℝ} {x : A → ℝ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveDivisibilityChain demand)
    (hx : FractionalMultiflow tail head s terminal demand x) :
    ∃ p : FiniteProbability (Routing tail head s terminal),
      p.IsBarycenter (fun r a => routingLoad tail head demand r a) x ∧
      ∀ r, 0 < p.weight r →
        ∀ a, |routingLoad tail head demand r a - x a| ≤ demand 0 := by
  obtain ⟨p, hp, herr⟩ := morellSkutella4_strict tail head hdag hterminal hchain hx
  exact ⟨p, hp, fun r hr a => (herr r hr a).le⟩

end Msverify
