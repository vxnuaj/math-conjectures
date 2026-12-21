/-
Morell and Skutella, Mathematical Programming 192 (2022), pp. 478, 491.
See ../../PROBLEM.md. This module states the question without decomposition,
sorting, or integrality assumptions. All paths keep arc identities.
-/
import Msverify.Shared.SSUF

namespace Msverify.C1

variable {V A : Type*} {k : ℕ} [NeZero k]

def Edge (tail head : A → V) (u v : V) : Prop :=
  ∃ a, tail a = u ∧ head a = v

/-- No nonempty directed walk returns to its starting vertex. -/
def Acyclic (tail head : A → V) : Prop :=
  ∀ v, ¬ Relation.TransGen (Edge tail head) v v

theorem ranked_iff_acyclic [Fintype V] (tail head : A → V) :
    IsRankedDAG tail head ↔ Acyclic tail head := by
  classical
  constructor
  · rintro ⟨rank, hr⟩
    have step : ∀ {u v}, Edge tail head u v → rank u < rank v := by
      rintro _ _ ⟨a, rfl, rfl⟩
      exact hr a
    have inc : ∀ {u v}, Relation.TransGen (Edge tail head) u v → rank u < rank v := by
      intro u v h
      induction h with
      | single h => exact step h
      | tail _ h ih => exact lt_trans ih (step h)
    exact fun v h => (lt_irrefl (rank v)) (inc h)
  · intro h
    let pred := fun v => Finset.univ.filter fun w =>
      Relation.TransGen (Edge tail head) w v
    refine ⟨fun v => (pred v).card, fun a => Finset.card_lt_card ?_⟩
    have e : Edge tail head (tail a) (head a) := ⟨a, rfl, rfl⟩
    constructor
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.tail e⟩
    · intro hsub
      have key : tail a ∈ pred (head a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single e⟩
      exact h _ (Finset.mem_filter.mp (hsub key)).2

noncomputable def largest (d : Fin k → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

theorem largest_eq_of_sorted {d : Fin k → ℝ} (hs : Antitone d) : largest d = d 0 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => hs (Fin.zero_le i))
  · exact Finset.le_sup' d (Finset.mem_univ 0)

variable [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Equation (1), using inflow minus outflow. The three clauses are
disjoint when destinations are distinct and separate from the source. -/
def EquationOne (tail head : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ)
    (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧
  (∀ i, -div tail head x (t i) = d i) ∧
  -div tail head x s = -(∑ i, d i) ∧
  ∀ v, v ≠ s → (∀ i, v ≠ t i) → -div tail head x v = 0

omit [DecidableEq A] [NeZero k] in
theorem equationOne_iff {tail head : A → V} {s : V} {t : Fin k → V}
    {d : Fin k → ℝ} {x : A → ℝ}
    (ht : Function.Injective t) (hne : ∀ i, t i ≠ s) :
    EquationOne tail head s t d x ↔ FractionalMultiflow tail head s t d x := by
  have dest (i : Fin k) : multiflowBalance s t d (t i) = -d i := by
    have e (j : Fin k) : t i = t j ↔ i = j := ht.eq_iff
    simp [multiflowBalance, realEndpointBalance, hne i, e]
  have src : multiflowBalance s t d s = ∑ i, d i := by
    simp [multiflowBalance, realEndpointBalance, fun i => (hne i).symm]
  have rest (v) (hvs : v ≠ s) (hvt : ∀ i, v ≠ t i) :
      multiflowBalance s t d v = 0 := by
    simp [multiflowBalance, realEndpointBalance, hvs, hvt]
  constructor
  · rintro ⟨hx, hd, hs, hz⟩
    refine ⟨hx, fun v => ?_⟩
    by_cases hvs : v = s
    · subst v
      rw [src]
      exact neg_injective hs
    by_cases hvt : ∃ i, v = t i
    · obtain ⟨i, rfl⟩ := hvt
      rw [dest, ← hd i, neg_neg]
    · have h := not_exists.mp hvt
      rw [rest v hvs h]
      exact neg_eq_zero.mp (hz v hvs h)
  · rintro ⟨hx, hb⟩
    exact ⟨hx, fun i => by rw [hb, dest, neg_neg], by rw [hb, src],
      fun v hvs hvt => by rw [hb, rest v hvs hvt, neg_zero]⟩

def Good (tail head : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ)
    (x : A → ℝ) : Prop :=
  ∃ p : Routing tail head s t, ∀ a,
    x a - largest d ≤ routingLoad tail head d p a ∧
    routingLoad tail head d p a ≤ x a + largest d

def Fails (tail head : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ)
    (x : A → ℝ) : Prop :=
  ∀ p : Routing tail head s t, ∃ a,
    routingLoad tail head d p a < x a - largest d ∨
    x a + largest d < routingLoad tail head d p a

omit [Fintype A] [DecidableEq V] in
theorem fails_iff {tail head : A → V} {s : V} {t : Fin k → V}
    {d : Fin k → ℝ} {x : A → ℝ} :
    Fails tail head s t d x ↔ ¬ Good tail head s t d x := by
  unfold Fails Good
  simp only [not_exists, not_forall, not_and_or, not_le]

/-- At a specified positive commodity count, under the distinct-node
reading of equation (1). The graph types can be arbitrary finite types. -/
def At (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ),
    Acyclic tail head → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → EquationOne tail head s t d x → Good tail head s t d x

def ConjectureOne : Prop := ∀ n : ℕ, At (n + 1)
def ThreeDemands : Prop := At 3

def CounterexampleAt (n : ℕ) [NeZero n] : Prop :=
  ∃ (V A : Type) (_fv : Fintype V) (fa : Fintype A) (ev : DecidableEq V)
    (ea : DecidableEq A) (tail head : A → V) (s : V) (t : Fin n → V)
    (d : Fin n → ℝ) (x : A → ℝ),
    letI := fa
    letI := ev
    letI := ea
    Acyclic tail head ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧
    (∀ i, 0 < d i) ∧ EquationOne tail head s t d x ∧ Fails tail head s t d x

theorem counterexampleAt_iff (n : ℕ) [NeZero n] :
    CounterexampleAt n ↔ ¬ At n := by
  unfold CounterexampleAt At
  simp only [fails_iff, not_forall, exists_prop]

theorem negation : (¬ ConjectureOne) ↔ ∃ n : ℕ, CounterexampleAt (n + 1) := by
  simp only [ConjectureOne, counterexampleAt_iff, not_forall]

end Msverify.C1

namespace Msverify.C1

variable {V A : Type*} {k : ℕ} [NeZero k]

omit [NeZero k] in
theorem exists_sort (d : Fin k → ℝ) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (d ∘ σ) := by
  let f : Fin k → ℝᵒᵈ := fun i => OrderDual.toDual (d i)
  exact ⟨Tuple.sort f, fun _ _ hij => Tuple.monotone_sort f hij⟩

theorem sorted_maximum {d : Fin k → ℝ} {σ : Equiv.Perm (Fin k)}
    (hs : Antitone (d ∘ σ)) : largest d = (d ∘ σ) 0 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact hs (Fin.zero_le j)
  · exact Finset.le_sup' d (Finset.mem_univ (σ 0))

omit [NeZero k] in
theorem permute_balance [DecidableEq V] (s : V) (t : Fin k → V) (d : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) (v : V) :
    multiflowBalance s (t ∘ σ) (d ∘ σ) v = multiflowBalance s t d v :=
  Equiv.sum_comp σ (fun i => realEndpointBalance s (t i) (d i) v)

omit [NeZero k] in
theorem unpermute [DecidableEq A] {tail head : A → V} {s : V} {t : Fin k → V}
    {d : Fin k → ℝ} (σ : Equiv.Perm (Fin k)) (r : Routing tail head s (t ∘ σ)) :
    ∃ p : Routing tail head s t,
      ∀ a, routingLoad tail head d p a = routingLoad tail head (d ∘ σ) r a := by
  let P := fun j => DirectedPath tail head s (t j)
  let p : Routing tail head s t := Equiv.piCongrLeft P σ r
  have ep (i) : p (σ i) = r i := Equiv.piCongrLeft_apply_apply P σ r i
  refine ⟨p, fun a => ?_⟩
  unfold routingLoad
  rw [← Equiv.sum_comp σ (fun j => d j * ((p j).flow a : ℝ))]
  exact Finset.sum_congr rfl fun i _ => by rw [ep]; rfl

/-- Aggregate, sorted version allowing coincident destinations. -/
def SortedAt (n : ℕ) [NeZero n] : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ),
    IsRankedDAG tail head → (∀ i, t i ≠ s) → (∀ i, 0 < d i) →
    Antitone d → FractionalMultiflow tail head s t d x →
    ∃ p : Routing tail head s t, ∀ a, |routingLoad tail head d p a - x a| ≤ d 0

theorem at_of_sorted (h : SortedAt k) : At k := by
  intro V A fv fa ev ea tail head s t d x hac ht hne hd hx
  have hf := (equationOne_iff ht hne).mp hx
  obtain ⟨σ, hs⟩ := exists_sort d
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1, fun v => ?_⟩
    rw [permute_balance, hf.2]
  obtain ⟨r, hr⟩ := h V A tail head s (t ∘ σ) (d ∘ σ) x
    ((ranked_iff_acyclic tail head).mpr hac) (fun i => hne (σ i))
    (fun i => hd (σ i)) hs flow
  obtain ⟨p, hp⟩ := unpermute (d := d) σ r
  refine ⟨p, fun a => ?_⟩
  rw [hp, sorted_maximum hs]
  have hb := abs_le.mp (hr a)
  constructor <;> linarith

end Msverify.C1
