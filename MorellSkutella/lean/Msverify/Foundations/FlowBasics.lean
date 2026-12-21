/-
# FlowBasics.lean — Stage 1 / F02, F03, F05, F06, F11

The path-decomposition predicate is an explicit external-input interface:
theorems using it list it as a hypothesis.  No path-decomposition axiom is
installed.  All other declarations in this file are proved from the finite
tail/head model.
-/
import Msverify.Foundations.Definitions

namespace Msverify

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- A nonnegative real `s`–`t` flow of value `value`. -/
def RealSTFlow (s t : V) (value : ℝ) (flow : A → ℝ) : Prop :=
  (∀ a, 0 ≤ flow a) ∧
    ∀ v, div tail head flow v = realEndpointBalance s t value v

/-- F02's exact decomposition interface over the finite type of stored
simple directed paths. -/
def PathDecomposition (s t : V) (value : ℝ) (flow : A → ℝ) : Prop :=
  ∃ weight : DirectedPath tail head s t → ℝ,
    (∀ p, 0 ≤ weight p) ∧
    (∑ p, weight p = value) ∧
    ∀ a, flow a = ∑ p, weight p * (p.flow a : ℝ)

omit [Fintype V] in
/-- F02's arc-load corollary, derived from the explicit decomposition
interface rather than assumed separately. -/
theorem PathDecomposition.flow_le_value
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow) (a : A) :
    flow a ≤ value := by
  obtain ⟨weight, hweight, hsum, hreconstruct⟩ := hdec
  rw [hreconstruct, ← hsum]
  apply Finset.sum_le_sum
  intro p _
  have hpath : (p.flow a : ℝ) ≤ 1 := by
    exact_mod_cast p.flow_le_one a
  nlinarith [hweight p]

omit [Fintype V] in
theorem PathDecomposition.flow_nonneg
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow) (a : A) :
    0 ≤ flow a := by
  obtain ⟨weight, hweight, _, hreconstruct⟩ := hdec
  rw [hreconstruct]
  apply Finset.sum_nonneg
  intro p _
  have hpath : (0 : ℝ) ≤ p.flow a := by
    exact_mod_cast p.flow_nonneg a
  exact mul_nonneg (hweight p) hpath

omit [Fintype V] [DecidableEq A] in
/-- Divergence commutes with real scalar multiplication. -/
theorem div_const_mul (z : ℝ) (flow : A → ℝ) (v : V) :
    div tail head (fun a => z * flow a) v =
      z * div tail head flow v := by
  unfold div
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_sub]

omit [Fintype V] [DecidableEq A] in
theorem realEndpointBalance_mul (s t : V) (z value : ℝ) (v : V) :
    z * realEndpointBalance s t value v =
      realEndpointBalance s t (z * value) v := by
  unfold realEndpointBalance
  split_ifs <;> ring

omit [Fintype V] [DecidableEq A] in
/-- F03, scaling clause. -/
theorem RealSTFlow.scale
    {s t : V} {value z : ℝ} {flow : A → ℝ}
    (hflow : RealSTFlow tail head s t value flow)
    (hz : 0 ≤ z) :
    RealSTFlow tail head s t (z * value) (fun a => z * flow a) := by
  constructor
  · intro a
    exact mul_nonneg hz (hflow.1 a)
  · intro v
    rw [div_const_mul, hflow.2, realEndpointBalance_mul]

omit [Fintype V] in
/-- F03, finite-sum clause. -/
theorem realSTFlow_sum
    {s : V} {terminal : I → V} {value : I → ℝ}
    {flow : I → A → ℝ}
    (hflow : ∀ i, RealSTFlow tail head s (terminal i) (value i) (flow i)) :
    FractionalMultiflow tail head s terminal value
      (fun a => ∑ i, flow i a) := by
  constructor
  · intro a
    exact Finset.sum_nonneg fun i _ => (hflow i).1 a
  · intro v
    rw [div_fintype_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (hflow i).2 v

omit [Fintype V] in
/-- The fixed decomposition in F01 is a fractional multiflow in the shared
graph interface. -/
theorem K3FractionalFlow.isFractional
    {K : K3Instance tail head}
    (X : K3FractionalFlow tail head K) :
    FractionalMultiflow tail head K.source K.terminal K.demand X.aggregate := by
  apply realSTFlow_sum tail head
  intro i
  exact ⟨X.nonneg i, X.divergence i⟩

namespace DirectedPath

variable {tail head}

/-- Integer number of path arcs in a finite arc set. -/
def arcCount {s t : V} (p : DirectedPath tail head s t)
    (E : Finset A) : ℤ :=
  ∑ a ∈ E, p.flow a

omit [Fintype V] in
theorem arcCount_eq_card {s t : V}
    (p : DirectedPath tail head s t) (E : Finset A) :
    p.arcCount E = ((E.filter fun a => a ∈ p.arcs).card : ℤ) := by
  classical
  unfold arcCount
  simp_rw [DirectedPath.flow, arcListFlow_eq_indicator p.arc_nodup]
  simp

omit [Fintype V] in
theorem arcCount_nonneg {s t : V}
    (p : DirectedPath tail head s t) (E : Finset A) :
    0 ≤ p.arcCount E := by
  rw [p.arcCount_eq_card]
  exact Int.natCast_nonneg _

omit [Fintype V] in
/-- F05's exact crossing identity. -/
theorem crossing_count {s t : V}
    (p : DirectedPath tail head s t) (S : Finset V) :
    p.arcCount (outCut tail head S) -
        p.arcCount (inCut tail head S) =
      (if s ∈ S then 1 else 0) - if t ∈ S then 1 else 0 := by
  have hcross := crossing_identity tail head p.flow S
  have hbalance := sum_endpointBalance s t 1 S
  calc
    p.arcCount (outCut tail head S) -
        p.arcCount (inCut tail head S) =
        ∑ v ∈ S, div tail head p.flow v := by
      exact hcross.symm
    _ = ∑ v ∈ S, endpointBalance s t 1 v := by
      apply Finset.sum_congr rfl
      intro v _
      exact DirectedPath.div_flow tail head p v
    _ = (if s ∈ S then 1 else 0) -
          if t ∈ S then 1 else 0 := hbalance

omit [Fintype V] in
/-- F05(o): exact entry count for a successor-closed set. -/
theorem inCount_of_successorClosed {s t : V}
    (p : DirectedPath tail head s t) (S : Finset V)
    (hclosed : outCut tail head S = ∅) :
    p.arcCount (inCut tail head S) =
      (if t ∈ S then 1 else 0) - if s ∈ S then 1 else 0 := by
  have h := p.crossing_count S
  rw [hclosed] at h
  by_cases hs : s ∈ S <;> by_cases ht : t ∈ S <;>
    simp [arcCount, hs, ht] at h ⊢ <;> omega

omit [Fintype V] in
/-- F05(a): with a unique exit and the source inside, entries are bounded
by use of that exit. -/
theorem inCount_le_uniqueExit_of_source_mem {s t : V}
    (p : DirectedPath tail head s t) (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit}) (hs : s ∈ S) :
    p.arcCount (inCut tail head S) ≤ p.flow exit := by
  have h := p.crossing_count S
  rw [hout] at h
  by_cases ht : t ∈ S <;>
    simp [arcCount, hs, ht] at h ⊢ <;> omega

omit [Fintype V] in
/-- F05(b): with a unique exit and the source outside, entries are bounded
by exit use plus terminal membership. -/
theorem inCount_le_uniqueExit_of_source_not_mem {s t : V}
    (p : DirectedPath tail head s t) (S : Finset V) (exit : A)
    (hout : outCut tail head S = {exit}) (hs : s ∉ S) :
    p.arcCount (inCut tail head S) ≤
      p.flow exit + if t ∈ S then 1 else 0 := by
  have h := p.crossing_count S
  rw [hout] at h
  by_cases ht : t ∈ S <;>
    simp [arcCount, hs, ht] at h ⊢ <;> omega

end DirectedPath

/-- Arc adjacency in the actual multigraph. -/
def ArcAdj (u v : V) : Prop :=
  ∃ a, tail a = u ∧ head a = v

/-- Directed reachability, including the length-zero path. -/
def CanReach (u v : V) : Prop :=
  Relation.ReflTransGen (ArcAdj tail head) u v

/-- A vertex set is successor-closed exactly when no arc leaves it. -/
def SuccessorClosed (S : Finset V) : Prop :=
  outCut tail head S = ∅

omit [Fintype V] in
theorem SuccessorClosed.head_mem
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    {a : A} (htail : tail a ∈ S) :
    head a ∈ S := by
  by_contra hhead
  have ha : a ∈ outCut tail head S := by
    simp [outCut, htail, hhead]
  rw [hclosed] at ha
  simp at ha

omit [Fintype V] in
theorem SuccessorClosed.reachable_mem
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    {u v : V} (hu : u ∈ S) (hreach : CanReach tail head u v) :
    v ∈ S := by
  induction hreach with
  | refl => exact hu
  | @tail w z _ hadj ih =>
      obtain ⟨a, hatail, hahead⟩ := hadj
      subst w
      subst z
      exact SuccessorClosed.head_mem
        (tail := tail) (head := head) hclosed ih

/-- F06 graph clause: no vertex outside a successor-closed set containing
the source is reachable from that source. -/
theorem not_reachable_of_successorClosed
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    {s v : V} (hs : s ∈ S) (hv : v ∉ S) :
    ¬ CanReach tail head s v :=
  fun hreach => hv (SuccessorClosed.reachable_mem
    (tail := tail) (head := head) hclosed hs hreach)

namespace DirectedPath

variable {tail head}

omit [Fintype V] in
/-- Every arc of a path starting in a successor-closed set has both
endpoints in that set. -/
theorem arc_endpoints_mem_of_successorClosed
    {s t : V} (p : DirectedPath tail head s t)
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    (hs : s ∈ S) :
    ∀ a ∈ p.arcs, tail a ∈ S ∧ head a ∈ S := by
  have aux :
      ∀ (arcs : List A) (hne : arcs ≠ []),
        arcs.IsChain (fun a b => head a = tail b) →
        tail (arcs.head hne) ∈ S →
        ∀ a ∈ arcs, tail a ∈ S ∧ head a ∈ S := by
    intro arcs
    induction arcs using List.twoStepInduction with
    | nil =>
        intro hne
        exact (hne rfl).elim
    | singleton first =>
        intro _ _ hfirstTail a ha
        have hafirst : a = first := by simpa using ha
        subst a
        exact ⟨hfirstTail,
          SuccessorClosed.head_mem
            (tail := tail) (head := head) hclosed hfirstTail⟩
    | cons_cons first second rest _ ih =>
        intro _ hchain hfirstTail a ha
        have hfirstHead : head first ∈ S :=
          SuccessorClosed.head_mem
            (tail := tail) (head := head) hclosed hfirstTail
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hfirstTail, hfirstHead⟩
        · have hsecondTail : tail second ∈ S := by
            rw [← hchain.rel]
            exact hfirstHead
          exact ih second (by simp) hchain.tail hsecondTail a ha
  apply aux p.arcs p.arcs_ne_nil p.chain
  rw [p.start_eq]
  exact hs

omit [Fintype V] in
theorem terminal_mem_of_successorClosed
    {s t : V} (p : DirectedPath tail head s t)
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    (hs : s ∈ S) :
    t ∈ S := by
  have hlast :=
    p.arc_endpoints_mem_of_successorClosed hclosed hs
      (p.arcs.getLast p.arcs_ne_nil)
      (List.getLast_mem p.arcs_ne_nil)
  rw [p.end_eq] at hlast
  exact hlast.2

omit [Fintype V] in
theorem flow_zero_on_inCut_of_successorClosed
    {s t : V} (p : DirectedPath tail head s t)
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    (hs : s ∈ S) {a : A} (ha : a ∈ inCut tail head S) :
    p.flow a = 0 := by
  rw [p.flow_eq_zero_iff_not_mem]
  intro hap
  have hends :=
    p.arc_endpoints_mem_of_successorClosed hclosed hs a hap
  have hcut := (Finset.mem_filter.mp ha).2
  exact hcut.1 hends.1

omit [Fintype V] in
/-- Every arc occurring in a directed path can reach the terminal from its
head. -/
theorem head_canReach_terminal_of_mem
    {s t : V} (p : DirectedPath tail head s t)
    {a : A} (ha : a ∈ p.arcs) :
    CanReach tail head (head a) t := by
  have aux :
      ∀ (arcs : List A) (target : V),
        arcs.IsChain (fun b c => head b = tail c) →
        (arcs.map head).getLast? = some target →
        ∀ a ∈ arcs,
          CanReach tail head (head a) target := by
    intro arcs
    induction arcs using List.twoStepInduction with
    | nil =>
        intro target _ _ a ha
        simp at ha
    | singleton first =>
        intro target _ hend a ha
        have hafirst : a = first := by simpa using ha
        subst a
        have htarget : head first = target := by simpa using hend
        subst target
        exact Relation.ReflTransGen.refl
    | cons_cons first second rest _ ih =>
        intro target hchain hend a ha
        have hendTail :
            ((second :: rest).map head).getLast? = some target := by
          simpa using hend
        rcases List.mem_cons.mp ha with hafirst | ha
        · subst a
          have hstep : ArcAdj tail head (head first) (head second) := by
            exact ⟨second, hchain.rel.symm, rfl⟩
          have htail :=
            ih second target hchain.tail hendTail second (by simp)
          exact htail.head hstep
        · exact ih second target hchain.tail hendTail a ha
  have hpEnd : (p.arcs.map head).getLast? = some t := by
    rw [List.getLast?_map]
    rw [List.getLast?_eq_getLast_of_ne_nil p.arcs_ne_nil]
    simpa using congrArg some p.end_eq
  exact aux p.arcs t p.chain hpEnd a ha

end DirectedPath

omit [Fintype V] in
/-- F06 flow clause, with F02 exposed as an explicit hypothesis. -/
theorem flow_zero_on_inCut_of_decomposition
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    {S : Finset V} (hclosed : SuccessorClosed tail head S)
    (hs : s ∈ S) {a : A} (ha : a ∈ inCut tail head S) :
    flow a = 0 := by
  obtain ⟨weight, hweight, _, hreconstruct⟩ := hdec
  rw [hreconstruct]
  apply Finset.sum_eq_zero
  intro p _
  rw [p.flow_zero_on_inCut_of_successorClosed hclosed hs ha]
  ring

/-- Vertices from which `target` is unreachable. -/
noncomputable def unreachableRegion (target : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ¬ CanReach tail head v target

/-- F11's first clause: the target-unreachable region is
successor-closed. -/
theorem unreachableRegion_successorClosed (target : V) :
    SuccessorClosed tail head
      (unreachableRegion (tail := tail) (head := head) target) := by
  classical
  by_contra hne
  obtain ⟨a, ha⟩ :=
    Finset.nonempty_iff_ne_empty.mpr hne
  have hcut := (Finset.mem_filter.mp ha).2
  have htail : ¬ CanReach tail head (tail a) target := by
    simpa [unreachableRegion] using hcut.1
  have hhead : CanReach tail head (head a) target := by
    simpa [unreachableRegion] using hcut.2
  apply htail
  have hstep : ArcAdj tail head (tail a) (head a) :=
    ⟨a, rfl, rfl⟩
  exact hhead.head hstep

/-- F11's support clause, with F02 exposed as an explicit hypothesis:
an `s`–`t` flow reconstructed from `s`–`t` paths vanishes on every arc
whose head cannot reach `t`. -/
theorem flow_zero_of_head_unreachable
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    {a : A}
    (ha : head a ∈
      unreachableRegion (tail := tail) (head := head) t) :
    flow a = 0 := by
  classical
  obtain ⟨weight, _, _, hreconstruct⟩ := hdec
  have hunreach :
      ¬ CanReach tail head (head a) t :=
    (Finset.mem_filter.mp ha).2
  rw [hreconstruct]
  apply Finset.sum_eq_zero
  intro p _
  have hnotmem : a ∉ p.arcs :=
    fun hap => hunreach (p.head_canReach_terminal_of_mem hap)
  rw [(p.flow_eq_zero_iff_not_mem a).mpr hnotmem]
  ring

end Msverify
