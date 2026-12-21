/-
Integral step of the proof of Morell–Skutella, Proposition 2
(Math. Programming 192, 2022, pp. 488–489).
See Chain.md for the argument, normalization and source details.
-/
import Msverify.ExternalInputs.MorellSkutella4

namespace Msverify

namespace FiniteProbability

variable {Ω : Type*} [Fintype Ω]

theorem expectation_add_const (p : FiniteProbability Ω) (f : Ω → ℝ) (c : ℝ) :
    p.expectation (fun ω => f ω + c) = p.expectation f + c := by
  simp only [expectation, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    p.sum_weight, one_mul]

theorem expectation_const_mul (p : FiniteProbability Ω) (c : ℝ) (f : Ω → ℝ) :
    p.expectation (fun ω => c * f ω) = c * p.expectation f := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _

end FiniteProbability

namespace Chain

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- The only possible integral flow of one unit to a non-source
destination on a ranked DAG is the load of a single path. -/
theorem singleton
    {s : V} {terminal : Fin 1 → V}
    {demand : Fin 1 → ℤ} {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveIntDivisibilityChain demand)
    (hlast : demand (Fin.last 0) = 1)
    (hf : IntegralMultiflow tail head s terminal demand flow) :
    IntegerRoutingDecomposition tail head (s := s) terminal demand flow (demand 0 - 1) := by
  classical
  obtain ⟨p, hp⟩ := exists_positive_directedPath tail head hdag
    hchain.1 hterminal hf (Fin.last 0)
  have hres := peel_last_unit tail head hf hlast p hp
  have hz := nonnegative_zero_div_eq_zero tail head hdag hres.1
    (fun v => by rw [hres.2]; simp [intMultiflowBalance])
  let route : Routing tail head s terminal :=
    extendLastRouting tail head (terminal := terminal) p (fun j => Fin.elim0 j)
  have hl : ∀ a, intRoutingLoad tail head demand route a = flow a := by
    intro a
    have h := congrFun hz a
    change flow a - p.flow a = 0 at h
    dsimp only [route]
    rw [intRoutingLoad_extendLast, hlast]
    simp [intRoutingLoad, sub_eq_zero.mp h]
  refine ⟨FiniteProbability.pure route, ?_, ?_⟩
  · intro a
    simp only [FiniteProbability.pure_expectation, hl]
  · intro r hr a
    have heq : r = route := by
      by_contra hne
      simp [hne] at hr
    rw [heq, hl, sub_self, abs_zero]
    exact sub_nonneg.mpr (hchain.positive 0)

omit [Fintype V] [DecidableEq V] in
/-- Delete a unit path and later append that very same path to every
routing in a decomposition of the residual. -/
theorem append_last
    {n : ℕ} {s : V} {terminal : Fin (n + 2) → V}
    {demand : Fin (n + 2) → ℤ} {flow : A → ℤ} {error : ℤ}
    (hlast : demand (Fin.last (n + 1)) = 1)
    (p : DirectedPath tail head s (terminal (Fin.last (n + 1))))
    (hres : IntegerRoutingDecomposition tail head (s := s)
      (fun i : Fin (n + 1) => terminal i.castSucc)
      (fun i : Fin (n + 1) => demand i.castSucc)
      (subtractPath tail head flow p) error) :
    IntegerRoutingDecomposition tail head (s := s) terminal demand flow error := by
  classical
  obtain ⟨P, hbary, herr⟩ := hres
  let ext := extendLastRouting tail head (terminal := terminal) p
  refine ⟨P.map ext, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_map]
    simp only [ext, intRoutingLoad_extendLast, hlast, one_mul, Int.cast_add]
    rw [FiniteProbability.expectation_add_const, hbary a]
    simp [subtractPath]
  · intro r hr a
    obtain ⟨r', rfl, hr'⟩ := P.exists_positive_of_map_weight_pos ext hr
    dsimp only [ext]
    rw [intRoutingLoad_extendLast, hlast, one_mul]
    have h := herr r' hr' a
    unfold subtractPath at h
    rwa [show ∀ x y z : ℤ, x + y - z = x - (z - y) from fun x y z => by ring]

/-- An integral point of a floor/ceiling box around a nonnegative
flow has the same divergence and remains nonnegative. -/
theorem box_multiflow
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ} {f : A → ℝ}
    (hpos : ∀ a, 0 ≤ f a)
    (g : IntegralBoxFlow tail head (fun a => ⌊f a⌋) (fun a => ⌈f a⌉)
      (intMultiflowBalance s terminal demand)) :
    IntegralMultiflow tail head s terminal demand g.value := by
  exact ⟨fun a => (Int.floor_nonneg.mpr (hpos a)).trans (g.lower_le a), g.div_value⟩

/-- Scale a barycenter on the normalized grid to the old integral demand
vector. Rounding the residual to the new grid costs at most q - 1. -/
theorem regrid
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ} {residual : A → ℤ} {q : ℤ}
    (hq : 0 < q) (hdiv : ∀ i, q ∣ demand i)
    (hres : IntegralMultiflow tail head s terminal demand residual)
    (ih : ∀ g, IntegralMultiflow tail head s terminal (quotientDemand demand q) g →
      IntegerRoutingDecomposition tail head (s := s) terminal
        (quotientDemand demand q) g (quotientDemand demand q 0 - 1)) :
    IntegerRoutingDecomposition tail head (s := s) terminal demand residual
      (demand 0 - 1) := by
  classical
  let f := fun a => (residual a : ℝ) / (q : ℝ)
  let bal := intMultiflowBalance s terminal (quotientDemand demand q)
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : ∀ a, 0 ≤ f a := fun a =>
    div_nonneg (by exact_mod_cast hres.1 a) hqReal.le
  have hbal : ∀ v, div tail head f v = (bal v : ℝ) := by
    intro v
    dsimp only [f, bal]
    rw [div_cast_div tail head residual hq.ne', hres.2,
      ← q_mul_intMultiflowBalance s terminal hdiv v, Int.cast_mul]
    field_simp
  obtain ⟨P, hP⟩ := floorCeilFlow_convex_decomposition tail head hf hbal
    (intMultiflowBalance_sum _ _ _)
  have hinner : ∀ g : IntegralBoxFlow tail head (fun a => ⌊f a⌋) (fun a => ⌈f a⌉) bal,
      IntegerRoutingDecomposition tail head (s := s) terminal (quotientDemand demand q)
        g.value (quotientDemand demand q 0 - 1) :=
    fun g => ih g.value (box_multiflow tail head hf g)
  unfold IntegerRoutingDecomposition at hinner
  choose K hK hErr using hinner
  refine ⟨P.bind K, ?_, ?_⟩
  · intro a
    rw [FiniteProbability.expectation_bind]
    simp only [← q_mul_intRoutingLoad tail head hdiv, Int.cast_mul,
      FiniteProbability.expectation_const_mul]
    have hb : ∀ g, (K g).expectation
        (fun r => (intRoutingLoad tail head (quotientDemand demand q) r a : ℝ)) =
        (g.value a : ℝ) := fun g => hK g a
    simp_rw [hb]
    rw [hP a]
    dsimp only [f]
    field_simp
  · intro r hr a
    obtain ⟨g, _, hrg⟩ := P.exists_positive_of_bind_weight_pos K hr
    have hround := scaled_floorCeil_error tail head (residual := residual) hq g a
    have hscaled := mul_le_mul_of_nonneg_left (hErr g r hrg a) hq.le
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq, mul_sub, q_mul_intRoutingLoad tail head hdiv,
      mul_sub, q_mul_quotientDemand hdiv 0, mul_one] at hscaled
    have tri := abs_sub_le (intRoutingLoad tail head demand r a) (q * g.value a) (residual a)
    omega

/-- Proposition 2 in units of the smallest demand. -/
theorem normalized
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ} {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hterminal : ∀ i, terminal i ≠ s)
    (hchain : PositiveIntDivisibilityChain demand)
    (hlast : demand (Fin.last n) = 1)
    (hf : IntegralMultiflow tail head s terminal demand flow) :
    IntegerRoutingDecomposition tail head (s := s) terminal demand flow (demand 0 - 1) := by
  induction n generalizing flow with
  | zero => exact singleton tail head hdag hterminal hchain hlast hf
  | succ n ih =>
    obtain ⟨p, hp⟩ := exists_positive_directedPath tail head hdag
      hchain.1 hterminal hf (Fin.last (n+1))
    have hres := peel_last_unit tail head hf hlast p hp
    have hq := hchain.positive (Fin.last n).castSucc
    have hdiv := secondLast_divides_init hchain
    apply append_last tail head hlast p
    apply regrid tail head hq hdiv hres
    intro g hg
    exact ih (fun i => hterminal i.castSucc)
      (quotient_chain (init_chain hchain) hq hdiv) (quotient_self_eq_one hq) hg

end Chain

end Msverify
