/-
# MorellSkutella4.lean — internal infrastructure toward Theorem 4

This file proves several ingredients from Section 4 of
Morell--Skutella:

* the integral-flow floor/ceiling decomposition and finite-probability
  infrastructure are imported from the shared layer;
* `exists_positive_directedPath` extracts an actual path in the common
  DAG and keeps parallel-arc identity.

The normalized induction uses these lemmas in `ChainInteger.lean`.
`Chain.lean` rescales the result and proves the graph theorem.
-/
import Msverify.Shared.DAGPathExtraction

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Positive integer demands, largest first, with every later demand
dividing every earlier demand. -/
def PositiveIntDivisibilityChain {k : ℕ}
    (demand : Fin (k + 1) → ℤ) : Prop :=
  (∀ i, 0 < demand i) ∧
    ∀ i j, i ≤ j → demand j ∣ demand i

namespace PositiveIntDivisibilityChain

variable {k : ℕ} {demand : Fin (k + 1) → ℤ}

theorem positive (h : PositiveIntDivisibilityChain demand) (i) :
    0 < demand i :=
  h.1 i

theorem nonneg (h : PositiveIntDivisibilityChain demand) (i) :
    0 ≤ demand i :=
  (h.1 i).le

theorem divides (h : PositiveIntDivisibilityChain demand)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    demand j ∣ demand i :=
  h.2 i j hij

theorem antitone (h : PositiveIntDivisibilityChain demand)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    demand j ≤ demand i := by
  obtain ⟨z, hz⟩ := h.divides hij
  have hzpos : 0 < z := by
    have hi := h.positive i
    have hj := h.positive j
    rw [hz] at hi
    nlinarith
  rw [hz]
  nlinarith [h.positive j]

/-- Restrict a chain by deleting its last demand. -/
theorem init (h : PositiveIntDivisibilityChain demand) {n : ℕ}
    (hk : k = n + 1) :
    PositiveIntDivisibilityChain
      (fun i : Fin (n + 1) => demand (hk ▸ i.castSucc)) := by
  subst k
  constructor
  · intro i
    exact h.positive i.castSucc
  · intro i j hij
    exact h.divides (Fin.castSucc_le_castSucc_iff.mpr hij)

end PositiveIntDivisibilityChain

/-- Divide an integer demand vector by a common positive divisor. -/
def quotientDemand {I : Type*} (demand : I → ℤ) (q : ℤ) (i : I) : ℤ :=
  demand i / q

theorem q_mul_quotientDemand
    {I : Type*} {demand : I → ℤ} {q : ℤ}
    (hdiv : ∀ i, q ∣ demand i) (i : I) :
    q * quotientDemand demand q i = demand i := by
  rw [quotientDemand, mul_comm]
  exact Int.ediv_mul_cancel (hdiv i)

theorem quotientDemand_positive
    {I : Type*} {demand : I → ℤ} {q : ℤ}
    (hq : 0 < q) (hdemand : ∀ i, 0 < demand i)
    (hdiv : ∀ i, q ∣ demand i) (i : I) :
    0 < quotientDemand demand q i := by
  have heq := q_mul_quotientDemand hdiv i
  nlinarith [hdemand i]

theorem quotient_chain
    {k : ℕ} {demand : Fin (k + 1) → ℤ} {q : ℤ}
    (hchain : PositiveIntDivisibilityChain demand)
    (hq : 0 < q) (hdiv : ∀ i, q ∣ demand i) :
    PositiveIntDivisibilityChain (quotientDemand demand q) := by
  constructor
  · exact quotientDemand_positive hq hchain.1 hdiv
  · intro i j hij
    obtain ⟨z, hz⟩ := hchain.divides hij
    refine ⟨z, ?_⟩
    have hi := q_mul_quotientDemand hdiv i
    have hj := q_mul_quotientDemand hdiv j
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc
      q * quotientDemand demand q i = demand i := hi
      _ = demand j * z := hz
      _ = (q * quotientDemand demand q j) * z := by rw [hj]
      _ = q * (quotientDemand demand q j * z) := by ring

theorem quotient_self_eq_one
    {I : Type*} {demand : I → ℤ} {i : I}
    (hpos : 0 < demand i) :
    quotientDemand demand (demand i) i = 1 := by
  unfold quotientDemand
  exact Int.ediv_self (ne_of_gt hpos)

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem endpointBalance_mul (s t : V) (q z : ℤ) (v : V) :
    endpointBalance s t (q * z) v =
      q * endpointBalance s t z v := by
  unfold endpointBalance
  split_ifs <;> ring

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem q_mul_intMultiflowBalance
    {I : Type*} [Fintype I]
    (s : V) (terminal : I → V)
    {demand : I → ℤ} {q : ℤ}
    (hdiv : ∀ i, q ∣ demand i) (v : V) :
    q * intMultiflowBalance s terminal
        (quotientDemand demand q) v =
      intMultiflowBalance s terminal demand v := by
  unfold intMultiflowBalance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← endpointBalance_mul]
  rw [q_mul_quotientDemand hdiv i]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem q_mul_intRoutingLoad
    {I : Type*} [Fintype I]
    {s : V} {terminal : I → V}
    {demand : I → ℤ} {q : ℤ}
    (hdiv : ∀ i, q ∣ demand i)
    (route : Routing tail head s terminal) (a : A) :
    q * intRoutingLoad tail head
        (quotientDemand demand q) route a =
      intRoutingLoad tail head demand route a := by
  unfold intRoutingLoad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, q_mul_quotientDemand hdiv i]

omit [Fintype V] [DecidableEq A] in
theorem div_cast_div
    (flow : A → ℤ) {q : ℤ} (hq : q ≠ 0) (v : V) :
    div tail head (fun a => (flow a : ℝ) / (q : ℝ)) v =
      (div (M := ℤ) tail head flow v : ℝ) / (q : ℝ) := by
  have hqReal : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  unfold div
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div]
  ring

theorem init_chain
    {n : ℕ} {demand : Fin (n + 2) → ℤ}
    (hchain : PositiveIntDivisibilityChain demand) :
    PositiveIntDivisibilityChain
      (fun i : Fin (n + 1) => demand i.castSucc) := by
  constructor
  · intro i
    exact hchain.positive i.castSucc
  · intro i j hij
    exact hchain.divides (Fin.castSucc_le_castSucc_iff.mpr hij)

theorem secondLast_divides_init
    {n : ℕ} {demand : Fin (n + 2) → ℤ}
    (hchain : PositiveIntDivisibilityChain demand)
    (i : Fin (n + 1)) :
    demand (Fin.last n).castSucc ∣ demand i.castSucc := by
  exact hchain.divides (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))

theorem scaled_floorCeil_error
    {balance : V → ℤ} {residual : A → ℤ} {q : ℤ}
    (hq : 0 < q)
    (g : IntegralBoxFlow tail head
      (fun a => ⌊(residual a : ℝ) / (q : ℝ)⌋)
      (fun a => ⌈(residual a : ℝ) / (q : ℝ)⌉)
      balance)
    (a : A) :
    |q * g.value a - residual a| ≤ q - 1 := by
  have hlt :=
    IntegralBoxFlow.floorCeil_error_lt_one tail head g a
  have hqReal : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hscaled :
      |((q * g.value a - residual a : ℤ) : ℝ)| < (q : ℝ) := by
    push_cast
    have hmul := mul_lt_mul_of_pos_left hlt hqReal
    rw [mul_one] at hmul
    have heq :
        (q : ℝ) *
            ((g.value a : ℝ) - (residual a : ℝ) / (q : ℝ)) =
          (q : ℝ) * (g.value a : ℝ) - (residual a : ℝ) := by
      field_simp [ne_of_gt hqReal]
    calc
      |(q : ℝ) * (g.value a : ℝ) - (residual a : ℝ)| =
          |(q : ℝ) *
            ((g.value a : ℝ) - (residual a : ℝ) / (q : ℝ))| := by
        rw [heq]
      _ = (q : ℝ) *
          |(g.value a : ℝ) - (residual a : ℝ) / (q : ℝ)| := by
        rw [abs_mul, abs_of_pos hqReal]
      _ < (q : ℝ) := hmul
  have hscaledInt : |q * g.value a - residual a| < q := by
    exact_mod_cast hscaled
  omega

omit [Fintype V] in
/-- Deleting a final unit demand after subtracting its positive path
leaves an integral multiflow for precisely the initial commodities. -/
theorem peel_last_unit
    {n : ℕ} {s : V}
    {terminal : Fin (n + 1) → V}
    {demand : Fin (n + 1) → ℤ}
    {flow : A → ℤ}
    (hflow : IntegralMultiflow tail head s terminal demand flow)
    (hlast : demand (Fin.last n) = 1)
    (p : DirectedPath tail head s (terminal (Fin.last n)))
    (hpositive : ∀ a ∈ p.arcs, 0 < flow a) :
    IntegralMultiflow tail head s
      (fun i : Fin n => terminal i.castSucc)
      (fun i : Fin n => demand i.castSucc)
      (subtractPath tail head flow p) := by
  constructor
  · exact subtractPath_nonneg tail head hflow.1 p hpositive
  · intro v
    rw [div_subtractPath, hflow.2]
    unfold intMultiflowBalance
    rw [Fin.sum_univ_castSucc, hlast]
    ring

/-- Append a fixed path for the final commodity to a routing of all
initial commodities. -/
def extendLastRouting
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    (lastPath : DirectedPath tail head s (terminal (Fin.last n)))
    (route :
      Routing tail head s (fun i : Fin n => terminal i.castSucc)) :
    Routing tail head s terminal :=
  fun i => Fin.lastCases lastPath route i

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem intRoutingLoad_extendLast
    {n : ℕ} {s : V} {terminal : Fin (n + 1) → V}
    (demand : Fin (n + 1) → ℤ)
    (lastPath : DirectedPath tail head s (terminal (Fin.last n)))
    (route :
      Routing tail head s (fun i : Fin n => terminal i.castSucc))
    (a : A) :
    intRoutingLoad tail head demand
        (extendLastRouting tail head lastPath route) a =
      intRoutingLoad tail head (fun i : Fin n => demand i.castSucc)
          route a +
        demand (Fin.last n) * lastPath.flow a := by
  unfold intRoutingLoad
  rw [Fin.sum_univ_castSucc]
  simp [extendLastRouting]

/-- Explicit finite convex decomposition property used in the normalized
integer-grid induction. -/
def IntegerRoutingDecomposition
    {n : ℕ} {s : V} (terminal : Fin (n + 1) → V)
    (demand : Fin (n + 1) → ℤ) (flow : A → ℤ)
    (error : ℤ) : Prop :=
  ∃ p : FiniteProbability (Routing tail head s terminal),
    FiniteProbability.IsBarycenter p
      (fun route a =>
        (intRoutingLoad tail head demand route a : ℝ))
      (fun a => (flow a : ℝ)) ∧
    ∀ route, 0 < p.weight route →
      ∀ a, |intRoutingLoad tail head demand route a - flow a| ≤ error

end Msverify
