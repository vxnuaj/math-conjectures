/- Goemans' question on finite directed graphs. See Cyclic.md.
   The graph may have cycles. Only the upper load bound is requested. -/
import Msverify.EstablishedBounds.CostQuestion
import Msverify.ExternalInputs.DGG.Cycles
import Msverify.Foundations.RealDecomposition
import Msverify.Shared.FiniteProbability

namespace Msverify.Goemans
open EstablishedBounds CostTransfer

variable {k : ℕ} [NeZero k]

/-- One routing must meet the upper bounds and the cost test together. -/
def Accept {V A : Type} [Fintype A] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x c : A → ℝ) : Prop :=
  ∃ p : Routing u v s t,
    (∀ a, routingLoad u v d p a ≤ x a + C1.largest d) ∧
    cost c (routingLoad u v d p) ≤ cost c x

/-- The aggregate may contain a circulation, even on a disconnected component. -/
def AggregateAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x c : A → ℝ),
    Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x → (∀ a, 0 ≤ c a) → Accept u v s t d x c

noncomputable def pathLoad {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin k → V}
    (w : (i : Fin k) → DirectedPath u v s (t i) → ℝ) (a : A) : ℝ :=
  ∑ i, ∑ p, w i p * (p.flow a : ℝ)

/-- Path inputs as in Ge, Xie, Li and Li, §2, Conjecture 2.4. -/
def PathAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ)
    (w : (i : Fin n) → DirectedPath u v s (t i) → ℝ) (c : A → ℝ),
    Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    (∀ i p, 0 ≤ w i p) → (∀ i, ∑ p, w i p = d i) → (∀ a, 0 ≤ c a) →
    Accept u v s t d (pathLoad w) c

private theorem restrict_cost {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p]
    (c x : A → ℝ) (h : ∀ a, ¬p a → x a = 0) :
    cost (c ∘ (@Subtype.val _ p)) (x ∘ Subtype.val) = cost c x := by
  unfold cost
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun a => c a * x a)]
  have hz : (∑ a : {a // ¬p a}, c a.val * x a.val) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [h a.val a.property, mul_zero]
  rw [hz, add_zero]
  rfl

omit [NeZero k] in
private theorem lift_support {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin k → V} {d : Fin k → ℝ} {y : A → ℝ}
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hy : FractionalMultiflow u v s t d y)
    (ac : C1.Acyclic (u ∘ (@Subtype.val _ fun a => 0 < y a)) (v ∘ Subtype.val))
    (c : A → ℝ) (R : ℝ → ℝ → Prop) (h0 : R 0 0)
    (dag : ∀ (B : Type) [Fintype B] [DecidableEq B] (i : B → A),
      C1.Acyclic (u ∘ i) (v ∘ i) → C1.EquationOne (u ∘ i) (v ∘ i) s t d (y ∘ i) →
      ∃ P : Routing (u ∘ i) (v ∘ i) s t,
        (∀ b, R (routingLoad (u ∘ i) (v ∘ i) d P b) (y (i b))) ∧
        cost (c ∘ i) (routingLoad (u ∘ i) (v ∘ i) d P) ≤ cost (c ∘ i) (y ∘ i)) :
    ∃ P : Routing u v s t,
      (∀ a, R (routingLoad u v d P a) (y a) ∧ (y a = 0 → routingLoad u v d P a = 0)) ∧
      cost c (routingLoad u v d P) ≤ cost c y := by
  let p := fun a => 0 < y a
  let U := u ∘ (@Subtype.val _ p)
  let W := v ∘ (@Subtype.val _ p)
  have hz (a) (ha : ¬p a) : y a = 0 := le_antisymm (not_lt.mp ha) (hy.1 a)
  have hy' : C1.EquationOne U W s t d (y ∘ Subtype.val) :=
    (C1.equationOne_iff hi ht).mpr ⟨fun a => hy.1 a.val, fun z =>
      (restrict_div p u v y hz z).trans (hy.2 z)⟩
  obtain ⟨P, hu, hcost⟩ := dag (Subtype p) Subtype.val ac hy'
  let Q : Routing u v s t := fun i => liftPath (P i)
  have present : routingLoad U W d P = routingLoad u v d Q ∘ Subtype.val := by
    funext a
    exact Finset.sum_congr rfl (fun i _ => by rw [show (Q i).flow a.val = _ from
      lift_present (P i) a])
  have absent (a) (ha : ¬p a) : routingLoad u v d Q a = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [show (Q i).flow a = 0 from lift_absent (P i) ha, Int.cast_zero, mul_zero]
  refine ⟨Q, fun a => ?_, ?_⟩
  · by_cases ha : p a
    · rw [present] at hu
      exact ⟨hu ⟨a, ha⟩, fun h => ((show 0 < y a from ha).ne' h).elim⟩
    rw [absent a ha, hz a ha]
    exact ⟨h0, fun _ => rfl⟩
  rwa [present, restrict_cost p c _ absent, restrict_cost p c _ hz] at hcost

/-- Cancel circulations and lift the routing on the remaining support. -/
theorem aggregate_of_dag (h : CostQuestion.At k false) : AggregateAt k := by
  intro V A fv fa ev ea u v s t d x c hi ht hd hx hc
  obtain ⟨y, hy, le, ac⟩ := DGG.cancel ((C1.equationOne_iff hi ht).mp hx)
  have hD : 0 < C1.largest d := (hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0))
  obtain ⟨P, hu, hcost⟩ := lift_support hi ht hy ac c (fun l z => l ≤ z + C1.largest d)
    (by simpa using hD.le) (fun B _ _ i hg hz => by
      obtain ⟨P, hu, _, hcost⟩ := h V B (u ∘ i) (v ∘ i) s t d (y ∘ i)
        (c ∘ i) hg hi ht hd hz (fun _ b => hc (i b))
      exact ⟨P, hu, hcost⟩)
  exact ⟨P, fun a => (hu a).1.trans (add_le_add (le a) le_rfl),
    hcost.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le a) (hc a))⟩

omit [NeZero k] in
theorem equation_of_weights {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin k → V} {d : Fin k → ℝ}
    {w : (i : Fin k) → DirectedPath u v s (t i) → ℝ}
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hw : ∀ i p, 0 ≤ w i p) (hs : ∀ i, ∑ p, w i p = d i) :
    C1.EquationOne u v s t d (pathLoad w) := by
  apply (C1.equationOne_iff hi ht).mpr
  exact fractionalMultiflow_of_pathDecomposition u v
    (commodity := fun i a => ∑ p, w i p * (p.flow a : ℝ))
    (fun i => ⟨w i, hw i, hs i, fun _ => rfl⟩) (fun _ => rfl)

theorem path_of_aggregate (h : AggregateAt k) : PathAt k := by
  intro V A fv fa ev ea u v s t d w c hi ht hd hw hs hc
  exact h V A u v s t d _ c hi ht hd (equation_of_weights hi ht hw hs) hc

theorem dag_of_path (h : PathAt k) : CostQuestion.At k false := by
  intro V A fv fa ev ea u v s t d x c ac hi ht hd hx hc
  obtain ⟨f, hf, he⟩ := FractionalMultiflow.exists_pathDecomposition u v
    ((C1.equationOne_iff hi ht).mp hx) ((C1.ranked_iff_acyclic u v).mpr ac) ht
    (fun i => (hd i).le)
  unfold PathDecomposition at hf
  choose w hw hs heq using hf
  have he' : pathLoad w = x := by
    funext a
    exact (Finset.sum_congr rfl (fun i _ => (heq i a).symm)).trans (he a)
  have good := h V A u v s t d w c hi ht hd hw hs (hc rfl)
  rw [he'] at good
  obtain ⟨P, hu, hcost⟩ := good
  exact ⟨P, hu, by simp, hcost⟩

theorem aggregate_iff : AggregateAt k ↔ CostQuestion.At k false :=
  ⟨fun h => dag_of_path (path_of_aggregate h), aggregate_of_dag⟩

theorem path_iff : PathAt k ↔ CostQuestion.At k false :=
  ⟨dag_of_path, fun h => path_of_aggregate (aggregate_of_dag h)⟩

/-- A stronger DAG premise for the mixture transfer. Costs here may be signed. -/
def StrictDagAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x c : A → ℝ),
    C1.Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x → ∃ p : Routing u v s t,
      (∀ a, |routingLoad u v d p a - x a| < C1.largest d) ∧
      cost c (routingLoad u v d p) ≤ cost c x

def StrictUpper {A : Type} (d : Fin k → ℝ) (x y : A → ℝ) : Prop :=
  ∀ a, y a < x a + C1.largest d ∧ (x a = 0 → y a = 0)

/-- A distribution supported on strictly upper-feasible routings, with mean
    bounded coordinatewise by the input. One distribution works for all costs. -/
def DominatedAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ),
    Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x →
    ∃ μ : FiniteProbability (Routing u v s t),
      (∀ a, μ.expectation (fun p => routingLoad u v d p a) ≤ x a) ∧
      ∀ p, 0 < μ.weight p → StrictUpper d x (routingLoad u v d p)

def StrictAccept {V A : Type} [Fintype A] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x c : A → ℝ) : Prop :=
  ∃ p : Routing u v s t,
    StrictUpper d x (routingLoad u v d p) ∧ cost c (routingLoad u v d p) ≤ cost c x

def StrictAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x c : A → ℝ),
    Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    C1.EquationOne u v s t d x → (∀ a, 0 ≤ c a) → StrictAccept u v s t d x c

def StrictPathAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ)
    (w : (i : Fin n) → DirectedPath u v s (t i) → ℝ) (c : A → ℝ),
    Function.Injective t → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    (∀ i p, 0 ≤ w i p) → (∀ i, ∑ p, w i p = d i) → (∀ a, 0 ≤ c a) →
    StrictAccept u v s t d (pathLoad w) c

/-- Cancellation is independent of cost. Apply signed cost separation at
    the resulting flow y, and use y ≤ x for the upper guarantees. -/
theorem dominated_of_dag (h : StrictDagAt k) : DominatedAt k := by
  intro V A fv fa ev ea u v s t d x hi ht hd hx
  obtain ⟨y, hy, le, ac⟩ := DGG.cancel ((C1.equationOne_iff hi ht).mp hx)
  have hD : 0 < C1.largest d := (hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0))
  let load := fun p : Routing u v s t => routingLoad u v d p
  let ok := fun p => StrictUpper d x (load p)
  have hull : y ∈ convexHull ℝ (load '' {p | ok p}) := by
    apply (route_hull_iff_cost load ok y).mpr
    intro c
    obtain ⟨P, hu, hcost⟩ := lift_support hi ht hy ac c (fun l z => |l - z| < C1.largest d)
      (by simpa using hD) (fun B _ _ i hg hz =>
        h V B (u ∘ i) (v ∘ i) s t d (y ∘ i) (c ∘ i) hg hi ht hd hz)
    refine ⟨P, fun a => ⟨?_, fun h0 => (hu a).2 (le_antisymm ((le a).trans_eq h0) (hy.1 a))⟩,
      hcost⟩
    change routingLoad u v d P a < x a + C1.largest d
    linarith [(abs_lt.mp (hu a).1).2, le a]
  obtain ⟨w, hn, hs, hw, hm⟩ := (route_hull_iff_weights load ok y).mp hull
  exact ⟨⟨w, hn, hs⟩, fun a => (hm a).le.trans (le a), fun p hp => hw p hp.ne'⟩

theorem strict_of_dominated (h : DominatedAt k) : StrictAt k := by
  intro V A fv fa ev ea u v s t d x c hi ht hd hx hc
  obtain ⟨μ, hm, hw⟩ := h V A u v s t d x hi ht hd hx
  let load := fun p : Routing u v s t => routingLoad u v d p
  let ok := fun p => 0 < μ.weight p
  let y := fun a => μ.expectation (fun p => load p a)
  have hull := (route_hull_iff_weights load ok y).mpr
    ⟨μ.weight, μ.nonneg, μ.sum_weight, fun p hp => (μ.nonneg p).lt_of_ne hp.symm, fun _ => rfl⟩
  obtain ⟨P, hp, hcost⟩ := (route_hull_iff_cost load ok y).mp hull c
  exact ⟨P, hw P hp,
    hcost.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hm a) (hc a))⟩

theorem strict_transfer (h : StrictDagAt k) : DominatedAt k ∧ StrictAt k ∧ StrictPathAt k := by
  have μ := dominated_of_dag h
  have g := strict_of_dominated μ
  refine ⟨μ, g, ?_⟩
  intro V A fv fa ev ea u v s t d w c hi ht hd hw hs hc
  exact g V A u v s t d _ c hi ht hd (equation_of_weights hi ht hw hs) hc

section Witness
open CostInstance CostInstance.Vertex
open scoped Classical

/-- The six nonzero path entries of the seven-vertex instance. -/
noncomputable def weights (i : Fin 3) (p : DirectedPath tail head s (t i)) : ℝ :=
  (if p = path (idx i) true then paidAmount (idx i) else 0) +
  (if p = path (idx i) false then freeAmount (idx i) else 0)

theorem weights_nonneg (i : Fin 3) (p : DirectedPath tail head s (t i)) : 0 ≤ weights i p := by
  unfold weights
  exact add_nonneg (by split; exact paidAmount_nonneg _; exact le_rfl)
    (by split; exact freeAmount_nonneg _; exact le_rfl)

theorem weights_sum (i : Fin 3) : ∑ p, weights i p = d i := by
  simpa [weights, Finset.sum_add_distrib, d] using paid_add_free (idx i)

theorem weights_load : pathLoad weights = x := by
  funext a
  have he (i : Fin 3) :
      (∑ p, weights i p * (p.flow a : ℝ)) = fractionalCommodity (idx i) a := by
    simp [weights, add_mul, ite_mul, Finset.sum_add_distrib, fractionalCommodity]
    rfl
  unfold pathLoad
  simp_rw [he]
  exact (Equiv.sum_comp idx (fun j => fractionalCommodity j a)).trans (fractionalCommodity_sum a)

theorem no_path_three : ¬ PathAt 3 := by
  intro h
  have bad := h Vertex Arc tail head s t d weights c injective distinct
    (fun i => realDemand_positive (idx i)) weights_nonneg weights_sum
    (fun a => by unfold c; exact_mod_cast arcCost_nonneg a)
  rw [weights_load] at bad
  obtain ⟨P, hu, hc⟩ := bad
  have hf : cost c x = 58 := real_fractional_cost_exact
  linarith [cost_lower P hu]

theorem no_aggregate_three : ¬ AggregateAt 3 := fun h => no_path_three (path_of_aggregate h)

end Witness

/-- Failure at m and validity at every smaller positive count.
    No monotonicity in the count is assumed. -/
def FirstFailure (Q : (n : ℕ) → [NeZero n] → Prop) (m : ℕ) [NeZero m] : Prop :=
  (¬ Q m) ∧ ∀ n : ℕ, [NeZero n] → n < m → Q n

private theorem first_three {Q : (n : ℕ) → [NeZero n] → Prop}
    (one : Q 1) (two : Q 2) (three : ¬ Q 3) : FirstFailure Q 3 := by
  refine ⟨three, ?_⟩
  intro n hn lt
  have hp := NeZero.ne n
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · exact one
  exact two

theorem minimum (one : CostQuestion.At 1 false) (two : CostQuestion.At 2 false) :
    FirstFailure AggregateAt 3 ∧ FirstFailure PathAt 3 :=
  ⟨first_three (aggregate_of_dag one) (aggregate_of_dag two) no_aggregate_three,
    first_three (path_iff.mpr one) (path_iff.mpr two) no_path_three⟩

end Msverify.Goemans
