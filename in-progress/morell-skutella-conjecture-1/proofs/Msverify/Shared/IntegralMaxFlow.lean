/-
# IntegralMaxFlow.lean — finite integral augmenting-path theorem

This is a graph-library-independent proof of the decision form of integral
max-flow/min-cut.  Vertices and arcs are finite types; parallel arcs are
represented by distinct arc values with equal endpoints.
-/
import Msverify.Shared.DirectedCuts
import Msverify.Shared.FiniteRelation

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Net supply `z` at `s`, net demand `z` at `t`, and zero elsewhere.
Unlike the usual nested-if notation, this is also correct when `s = t`. -/
def endpointBalance (s t : V) (z : ℤ) (v : V) : ℤ :=
  (if v = s then z else 0) - if v = t then z else 0

/-- Integral capacity box. -/
def CapacityBound (capacity flow : A → ℤ) : Prop :=
  ∀ a, 0 ≤ flow a ∧ flow a ≤ capacity a

/-- Add the signed amount `z` on one arc. -/
def addOnArc (flow : A → ℤ) (a : A) (z : ℤ) (b : A) : ℤ :=
  flow b + if b = a then z else 0

omit [Fintype V] in
theorem div_addOnArc (flow : A → ℤ) (a : A) (z : ℤ) (v : V) :
    div tail head (addOnArc flow a z) v =
      div tail head flow v +
        ((if tail a = v then z else 0) -
          if head a = v then z else 0) := by
  classical
  unfold div addOnArc
  simp_rw [Finset.sum_add_distrib]
  simp
  ring

/-- A forward residual copy or a backward residual copy of one original
arc, oriented from `u` to `v`. -/
def ResidualAdj (capacity flow : A → ℤ) (u v : V) : Prop :=
  (∃ a, tail a = u ∧ head a = v ∧ flow a < capacity a) ∨
    ∃ a, head a = u ∧ tail a = v ∧ 0 < flow a

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem endpointBalance_trans (u v t : V) (w : V) :
    endpointBalance v t 1 w + endpointBalance u v 1 w =
      endpointBalance u t 1 w := by
  unfold endpointBalance
  split_ifs <;> omega

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem endpointBalance_add (s t : V) (q z : ℤ) (w : V) :
    endpointBalance s t q w + endpointBalance s t z w =
      endpointBalance s t (q + z) w := by
  unfold endpointBalance
  split_ifs <;> ring

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem sum_endpointBalance (s t : V) (z : ℤ) (S : Finset V) :
    (∑ v ∈ S, endpointBalance s t z v) =
      (if s ∈ S then z else 0) - if t ∈ S then z else 0 := by
  classical
  unfold endpointBalance
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem forward_arc_delta (u v w : V) :
    ((if u = w then (1 : ℤ) else 0) - if v = w then 1 else 0) =
      endpointBalance u v 1 w := by
  simp [endpointBalance, eq_comm]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem backward_arc_delta (u v w : V) :
    ((if v = w then (-1 : ℤ) else 0) - if u = w then -1 else 0) =
      endpointBalance u v 1 w := by
  by_cases hu : u = w <;> by_cases hv : v = w <;>
    simp [endpointBalance, hu, hv, eq_comm]

omit [Fintype V] in
/-- A simple residual vertex chain supports a one-unit augmentation.  The
last conjunct records where the flow changed; it makes the induction sound:
the first arc of a simple chain cannot already have been changed by the
remaining suffix. -/
theorem augment_simple_residual_chain
    {capacity flow : A → ℤ} {u t : V} {vertices : List V}
    (hbound : CapacityBound capacity flow)
    (hnodup : (u :: vertices).Nodup)
    (hchain :
      (u :: vertices).IsChain (ResidualAdj tail head capacity flow))
    (hlast : (u :: vertices).getLast? = some t) :
    ∃ augmented : A → ℤ,
      CapacityBound capacity augmented ∧
        (∀ w, div tail head augmented w =
          div tail head flow w + endpointBalance u t 1 w) ∧
        ∀ a, augmented a ≠ flow a →
          tail a ∈ u :: vertices ∧ head a ∈ u :: vertices := by
  induction vertices generalizing u with
  | nil =>
      have hut : u = t := by simpa using hlast
      subst t
      refine ⟨flow, hbound, ?_, ?_⟩
      · intro w
        simp [endpointBalance]
      · intro a ha
        exact (ha rfl).elim
  | cons v rest ih =>
      have hunot : u ∉ v :: rest := (List.nodup_cons.mp hnodup).1
      have htailnodup : (v :: rest).Nodup :=
        (List.nodup_cons.mp hnodup).2
      have hstep : ResidualAdj tail head capacity flow u v := hchain.rel
      have htailchain :
          (v :: rest).IsChain (ResidualAdj tail head capacity flow) :=
        hchain.tail
      have htaillast : (v :: rest).getLast? = some t := by
        simpa using hlast
      obtain ⟨suffixFlow, hsuffixBound, hsuffixDiv, hsuffixSupport⟩ :=
        ih htailnodup htailchain htaillast
      rcases hstep with hforward | hbackward
      · obtain ⟨a, hatail, hahead, hares⟩ := hforward
        have hsuffix_a : suffixFlow a = flow a := by
          by_contra hne
          have hs := hsuffixSupport a hne
          apply hunot
          simpa [hatail] using hs.1
        let augmented := addOnArc suffixFlow a 1
        refine ⟨augmented, ?_, ?_, ?_⟩
        · intro b
          by_cases hba : b = a
          · subst b
            have hbase := hbound a
            change
              0 ≤ addOnArc suffixFlow a 1 a ∧
                addOnArc suffixFlow a 1 a ≤ capacity a
            simp only [addOnArc]
            rw [hsuffix_a]
            omega
          · simpa [augmented, addOnArc, hba] using hsuffixBound b
        · intro w
          change div tail head (addOnArc suffixFlow a 1) w =
            div tail head flow w + endpointBalance u t 1 w
          rw [div_addOnArc, hsuffixDiv]
          rw [hatail, hahead]
          rw [forward_arc_delta]
          rw [add_assoc, endpointBalance_trans]
        · intro b hb
          by_cases hba : b = a
          · subst b
            constructor
            · simp [hatail]
            · simp [hahead]
          · have hsuffix_ne : suffixFlow b ≠ flow b := by
              intro heq
              apply hb
              simp [augmented, addOnArc, hba, heq]
            have hs := hsuffixSupport b hsuffix_ne
            exact ⟨by simp [hs.1], by simp [hs.2]⟩
      · obtain ⟨a, hahead, hatail, hares⟩ := hbackward
        have hsuffix_a : suffixFlow a = flow a := by
          by_contra hne
          have hs := hsuffixSupport a hne
          apply hunot
          simpa [hahead] using hs.2
        let augmented := addOnArc suffixFlow a (-1)
        refine ⟨augmented, ?_, ?_, ?_⟩
        · intro b
          by_cases hba : b = a
          · subst b
            have hbase := hbound a
            have hupper := hsuffixBound a
            change
              0 ≤ addOnArc suffixFlow a (-1) a ∧
                addOnArc suffixFlow a (-1) a ≤ capacity a
            simp only [addOnArc]
            rw [hsuffix_a]
            omega
          · simpa [augmented, addOnArc, hba] using hsuffixBound b
        · intro w
          change div tail head (addOnArc suffixFlow a (-1)) w =
            div tail head flow w + endpointBalance u t 1 w
          rw [div_addOnArc, hsuffixDiv]
          rw [hatail, hahead]
          rw [backward_arc_delta]
          rw [add_assoc, endpointBalance_trans]
        · intro b hb
          by_cases hba : b = a
          · subst b
            constructor
            · simp [hatail]
            · simp [hahead]
          · have hsuffix_ne : suffixFlow b ≠ flow b := by
              intro heq
              apply hb
              simp [augmented, addOnArc, hba, heq]
            have hs := hsuffixSupport b hsuffix_ne
            exact ⟨by simp [hs.1], by simp [hs.2]⟩

/-- A flow whose integer value lies between zero and the requested target. -/
def FeasibleBelow (s t : V) (r : ℤ) (capacity flow : A → ℤ) : Prop :=
  ∃ q : ℤ,
    0 ≤ q ∧ q ≤ r ∧ CapacityBound capacity flow ∧
      ∀ v, div tail head flow v = endpointBalance s t q v

omit [Fintype V] [DecidableEq A] in
theorem feasibleBelow_finite (s t : V) (r : ℤ) (capacity : A → ℤ) :
    {flow : A → ℤ | FeasibleBelow tail head s t r capacity flow}.Finite := by
  classical
  apply
    (Set.Finite.pi'
      (fun a : A => Set.finite_Icc (0 : ℤ) (capacity a))).subset
  intro flow hflow a
  exact hflow.choose_spec.2.2.1 a

omit [Fintype V] [DecidableEq A] in
theorem source_value_of_endpointBalance
    {s t : V} {q : ℤ} {flow : A → ℤ} (hst : s ≠ t)
    (hdiv : ∀ v, div tail head flow v = endpointBalance s t q v) :
    div tail head flow s = q := by
  rw [hdiv]
  simp [endpointBalance, hst]

/-- **Finite integral max-flow/min-cut, sufficiency in decision form.**
If every `s`-`t` cut has capacity at least the nonnegative integer `r`,
then an integral flow of value exactly `r` exists. -/
theorem integralSTFlow_of_cut
    {s t : V} {r : ℤ} {capacity : A → ℤ}
    (hst : s ≠ t) (hr : 0 ≤ r)
    (hcap : ∀ a, 0 ≤ capacity a)
    (hcut : ∀ S : Finset V, s ∈ S → t ∉ S →
      r ≤ ∑ a ∈ outCut tail head S, capacity a) :
    ∃ flow : A → ℤ,
      CapacityBound capacity flow ∧
        ∀ v, div tail head flow v = endpointBalance s t r v := by
  classical
  let feasible : Set (A → ℤ) :=
    {flow | FeasibleBelow tail head s t r capacity flow}
  have hfinite : feasible.Finite := by
    exact feasibleBelow_finite tail head s t r capacity
  have hnonempty : feasible.Nonempty := by
    refine ⟨fun _ => 0, ?_⟩
    refine ⟨0, le_rfl, hr, ?_, ?_⟩
    · intro a
      exact ⟨le_rfl, hcap a⟩
    · intro v
      simp [div, endpointBalance]
  obtain ⟨flow, hflow, hmax⟩ :=
    Set.exists_max_image feasible (fun f => div tail head f s)
      hfinite hnonempty
  obtain ⟨q, hqnonneg, hqle, hbound, hdiv⟩ := hflow
  have hflowValue : div tail head flow s = q :=
    source_value_of_endpointBalance tail head hst hdiv
  by_cases hqr : q = r
  · refine ⟨flow, hbound, ?_⟩
    intro v
    simpa [hqr] using hdiv v
  have hqlt : q < r := lt_of_le_of_ne hqle hqr
  let residual : V → V → Prop :=
    ResidualAdj tail head capacity flow
  let reachable : Finset V :=
    Finset.univ.filter
      (fun v => Relation.ReflTransGen residual s v)
  have hreach_iff (v : V) :
      v ∈ reachable ↔ Relation.ReflTransGen residual s v := by
    simp [reachable]
  have hsreach : s ∈ reachable :=
    (hreach_iff s).2 Relation.ReflTransGen.refl
  have htreach : t ∉ reachable := by
    intro htmem
    have hstpath : Relation.ReflTransGen residual s t :=
      (hreach_iff t).1 htmem
    obtain ⟨vertices, hnodup, hchain, hlast⟩ :=
      List.exists_nodup_isChain_cons_of_relationReflTransGen hstpath
    obtain ⟨augmented, haugBound, haugDiv, _⟩ :=
      augment_simple_residual_chain tail head hbound hnodup hchain hlast
    have haugEndpoint :
        ∀ v, div tail head augmented v =
          endpointBalance s t (q + 1) v := by
      intro v
      rw [haugDiv, hdiv, endpointBalance_add]
    have haugFeasible : augmented ∈ feasible := by
      exact ⟨q + 1, by omega, by omega, haugBound, haugEndpoint⟩
    have hmaxAug := hmax augmented haugFeasible
    have haugValue :
        div tail head augmented s = q + 1 :=
      source_value_of_endpointBalance tail head hst haugEndpoint
    rw [haugValue, hflowValue] at hmaxAug
    omega
  have houtSaturated :
      ∀ a ∈ outCut tail head reachable, flow a = capacity a := by
    intro a ha
    have hacut : tail a ∈ reachable ∧ head a ∉ reachable := by
      simpa [outCut] using ha
    by_contra hne
    have hres : flow a < capacity a :=
      lt_of_le_of_ne (hbound a).2 hne
    have htailReach :
        Relation.ReflTransGen residual s (tail a) :=
      (hreach_iff (tail a)).1 hacut.1
    have hstep : residual (tail a) (head a) := by
      exact Or.inl ⟨a, rfl, rfl, hres⟩
    have hheadReach := htailReach.tail hstep
    exact hacut.2 ((hreach_iff (head a)).2 hheadReach)
  have hinZero :
      ∀ a ∈ inCut tail head reachable, flow a = 0 := by
    intro a ha
    have hacut : tail a ∉ reachable ∧ head a ∈ reachable := by
      simpa [inCut] using ha
    by_contra hne
    have hpos : 0 < flow a :=
      lt_of_le_of_ne (hbound a).1 (Ne.symm hne)
    have hheadReach :
        Relation.ReflTransGen residual s (head a) :=
      (hreach_iff (head a)).1 hacut.2
    have hstep : residual (head a) (tail a) := by
      exact Or.inr ⟨a, rfl, rfl, hpos⟩
    have htailReach := hheadReach.tail hstep
    exact hacut.1 ((hreach_iff (tail a)).2 htailReach)
  have hsumDiv :
      (∑ v ∈ reachable, div tail head flow v) = q := by
    calc
      (∑ v ∈ reachable, div tail head flow v) =
          ∑ v ∈ reachable, endpointBalance s t q v := by
            apply Finset.sum_congr rfl
            intro v _
            exact hdiv v
      _ = q := by
        rw [sum_endpointBalance]
        simp [hsreach, htreach]
  have houtEq :
      (∑ a ∈ outCut tail head reachable, flow a) =
        ∑ a ∈ outCut tail head reachable, capacity a := by
    apply Finset.sum_congr rfl
    intro a ha
    exact houtSaturated a ha
  have hinEq :
      (∑ a ∈ inCut tail head reachable, flow a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact hinZero a ha
  have hcutEq :
      q = ∑ a ∈ outCut tail head reachable, capacity a := by
    calc
      q = ∑ v ∈ reachable, div tail head flow v := hsumDiv.symm
      _ = (∑ a ∈ outCut tail head reachable, flow a) -
          ∑ a ∈ inCut tail head reachable, flow a :=
        crossing_identity tail head flow reachable
      _ = ∑ a ∈ outCut tail head reachable, capacity a := by
        rw [houtEq, hinEq, sub_zero]
  have hcutLower := hcut reachable hsreach htreach
  rw [← hcutEq] at hcutLower
  omega

end Msverify
