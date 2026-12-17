/-
# DAGPathExtraction.lean — positive path extraction and peeling

An integral aggregate multiflow on a finite DAG contains an actual
positive-flow path from the common source to every positive-demand
terminal.  The proof traces positive incoming arcs backwards; the
topological rank is the termination measure.  Vertex-chain cycle erasure
and explicit arc selection retain parallel-arc identity.
-/
import Msverify.Shared.IntegralFlowDecomposition

namespace Msverify

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Positive-flow adjacency between vertices, retaining an existential
witness for the actual arc. -/
def PositiveAdj (flow : A → ℤ) (u v : V) : Prop :=
  ∃ a, tail a = u ∧ head a = v ∧ 0 < flow a

omit [Fintype V] in
theorem exists_positive_incoming_of_div_neg
    {flow : A → ℤ} (hflow : ∀ a, 0 ≤ flow a)
    {v : V} (hdiv : div tail head flow v < 0) :
    ∃ a, head a = v ∧ 0 < flow a := by
  classical
  have houtNonneg :
      0 ≤ ∑ a ∈ Finset.univ.filter (fun a => tail a = v), flow a :=
    Finset.sum_nonneg fun a _ => hflow a
  have hinPos :
      0 < ∑ a ∈ Finset.univ.filter (fun a => head a = v), flow a := by
    unfold div at hdiv
    linarith
  obtain ⟨a, ha, hapos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun a _ => hflow a)).mp hinPos
  exact ⟨a, (Finset.mem_filter.mp ha).2, hapos⟩

omit [Fintype V] in
theorem exists_positive_incoming_of_outgoing
    {flow : A → ℤ} (hflow : ∀ a, 0 ≤ flow a)
    {v : V} (hdiv : div tail head flow v ≤ 0)
    (hout : ∃ a, tail a = v ∧ 0 < flow a) :
    ∃ a, head a = v ∧ 0 < flow a := by
  classical
  obtain ⟨outArc, houtTail, houtPos⟩ := hout
  have houtSumPos :
      0 < ∑ a ∈ Finset.univ.filter (fun a => tail a = v), flow a := by
    apply (Finset.sum_pos_iff_of_nonneg
      (fun a _ => hflow a)).mpr
    exact ⟨outArc,
      Finset.mem_filter.mpr ⟨Finset.mem_univ outArc, houtTail⟩,
      houtPos⟩
  have hinPos :
      0 < ∑ a ∈ Finset.univ.filter (fun a => head a = v), flow a := by
    unfold div at hdiv
    linarith
  obtain ⟨a, ha, hapos⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun a _ => hflow a)).mp hinPos
  exact ⟨a, (Finset.mem_filter.mp ha).2, hapos⟩

/-- Backward tracing in a ranked DAG reaches the unique positive-balance
source. -/
theorem positive_reachable_terminal
    {s : V} {terminal : I → V} {demand : I → ℤ}
    {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hdemand : ∀ i, 0 < demand i)
    (hterminal : ∀ i, terminal i ≠ s)
    (hflow : IntegralMultiflow tail head s terminal demand flow)
    (i : I) :
    Relation.ReflTransGen (PositiveAdj tail head flow) s (terminal i) := by
  classical
  obtain ⟨rank, hrank⟩ := hdag
  have hdemandNonneg : ∀ j, 0 ≤ demand j :=
    fun j => (hdemand j).le
  have aux :
      ∀ n : ℕ, ∀ v : V, rank v = n →
        (v = terminal i ∨ ∃ a, tail a = v ∧ 0 < flow a) →
        Relation.ReflTransGen (PositiveAdj tail head flow) s v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hv hreason
        by_cases hvs : v = s
        · subst v
          exact Relation.ReflTransGen.refl
        · have hincoming : ∃ a, head a = v ∧ 0 < flow a := by
            rcases hreason with hvtarget | hvout
            · subst v
              apply exists_positive_incoming_of_div_neg tail head hflow.1
              rw [hflow.2]
              exact intMultiflowBalance_terminal_neg
                hdemandNonneg hdemand hterminal i
            · apply exists_positive_incoming_of_outgoing
                tail head hflow.1
              · rw [hflow.2]
                exact intMultiflowBalance_nonpos_of_ne_source
                  hdemandNonneg hvs
              · exact hvout
          obtain ⟨a, hahead, hapos⟩ := hincoming
          let u := tail a
          have hurank : rank u < n := by
            dsimp [u]
            rw [← hv]
            have h := hrank a
            rw [hahead] at h
            exact h
          have huReach :
              Relation.ReflTransGen
                (PositiveAdj tail head flow) s u := by
            apply ih (rank u) hurank u rfl
            right
            exact ⟨a, rfl, hapos⟩
          apply huReach.tail
          exact ⟨a, rfl, hahead, hapos⟩
  exact aux (rank (terminal i)) (terminal i) rfl (Or.inl rfl)

/-- Select actual arcs from a nontrivial positive-adjacency vertex chain. -/
theorem exists_arcList_of_positive_chain
    {flow : A → ℤ} {u v : V} (rest : List V)
    (hchain :
      (u :: v :: rest).IsChain (PositiveAdj tail head flow)) :
    ∃ arcs : List A,
      ∃ harcsNe : arcs ≠ [],
      tail (arcs.head harcsNe) = u ∧
      arcs.map head = v :: rest ∧
      arcs.IsChain (fun a b => head a = tail b) ∧
      ∀ a ∈ arcs, 0 < flow a := by
  induction rest generalizing u v with
  | nil =>
      obtain ⟨a, hatail, hahead, hapos⟩ := hchain.rel
      refine ⟨[a], by simp, ?_, ?_, ?_, ?_⟩
      · simpa using hatail
      · simp [hahead]
      · simp
      · intro b hb
        have hba : b = a := by simpa using hb
        subst b
        exact hapos
  | cons w rest ih =>
      obtain ⟨a, hatail, hahead, hapos⟩ := hchain.rel
      obtain ⟨arcs, harcsNe, harcsStart, harcsMap,
          harcsChain, harcsPos⟩ :=
        ih (u := v) (v := w) hchain.tail
      refine ⟨a :: arcs, by simp, ?_, ?_, ?_, ?_⟩
      · simpa using hatail
      · simp [hahead, harcsMap]
      · apply harcsChain.cons
        intro b hb
        rw [List.head?_eq_some_head harcsNe] at hb
        simp at hb
        subst b
        rw [hahead, harcsStart]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hapos
        · exact harcsPos b hb

/-- Every positive-demand terminal has a genuine simple path whose every
arc carries at least one unit of the integral aggregate flow. -/
theorem exists_positive_directedPath
    {s : V} {terminal : I → V} {demand : I → ℤ}
    {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hdemand : ∀ i, 0 < demand i)
    (hterminal : ∀ i, terminal i ≠ s)
    (hflow : IntegralMultiflow tail head s terminal demand flow)
    (i : I) :
    ∃ p : DirectedPath tail head s (terminal i),
      ∀ a ∈ p.arcs, 0 < flow a := by
  classical
  have hreach :=
    positive_reachable_terminal tail head hdag hdemand hterminal hflow i
  obtain ⟨vertices, hverticesNodup, hverticesChain, hverticesLast⟩ :=
    List.exists_nodup_isChain_cons_of_relationReflTransGen hreach
  have hverticesNe : vertices ≠ [] := by
    intro hnil
    subst vertices
    simp at hverticesLast
    exact hterminal i hverticesLast.symm
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hverticesNe
  obtain ⟨arcs, harcsNe, harcsStart, harcsMap,
      harcsChain, harcsPos⟩ :=
    exists_arcList_of_positive_chain tail head rest hverticesChain
  have harcsNodup : arcs.Nodup := by
    apply List.Nodup.of_map head
    rw [harcsMap]
    exact hverticesNodup.tail
  have hendOpt : (arcs.map head).getLast? = some (terminal i) := by
    rw [harcsMap]
    simpa using hverticesLast
  have harcsEnd : head (arcs.getLast harcsNe) = terminal i := by
    rw [List.getLast?_map,
      List.getLast?_eq_getLast_of_ne_nil harcsNe] at hendOpt
    exact Option.some.inj hendOpt
  let p : DirectedPath tail head s (terminal i) :=
    { arcs := arcs
      arcs_ne_nil := harcsNe
      arc_nodup := harcsNodup
      start_eq := harcsStart
      end_eq := harcsEnd
      chain := harcsChain
      vertex_nodup := by simpa [harcsMap] using hverticesNodup }
  exact ⟨p, harcsPos⟩

/-- Subtract one unit on every arc of a stored path. -/
def subtractPath
    {s t : V} (flow : A → ℤ)
    (p : DirectedPath tail head s t) (a : A) : ℤ :=
  flow a - p.flow a

omit [Fintype V] in
theorem subtractPath_nonneg
    {s t : V} {flow : A → ℤ}
    (hflow : ∀ a, 0 ≤ flow a)
    (p : DirectedPath tail head s t)
    (hpositive : ∀ a ∈ p.arcs, 0 < flow a)
    (a : A) :
    0 ≤ subtractPath tail head flow p a := by
  rcases p.flow_eq_zero_or_one a with hzero | hone
  · simp [subtractPath, hzero, hflow a]
  · have hmem : a ∈ p.arcs :=
      (p.flow_eq_one_iff_mem a).mp hone
    have hpos := hpositive a hmem
    simp [subtractPath, hone]
    omega

omit [Fintype V] in
theorem div_subtractPath
    {s t : V} (flow : A → ℤ)
    (p : DirectedPath tail head s t) (v : V) :
    div tail head (subtractPath tail head flow p) v =
      div tail head flow v - endpointBalance s t 1 v := by
  calc
    div tail head (subtractPath tail head flow p) v =
        div tail head flow v - div tail head p.flow v := by
      unfold subtractPath div
      simp_rw [Finset.sum_sub_distrib]
      ring
    _ = div tail head flow v - endpointBalance s t 1 v := by
      rw [p.div_flow]

/-- A nonnegative circulation on a finite ranked DAG is identically
zero. -/
theorem nonnegative_zero_div_eq_zero
    {flow : A → ℤ}
    (hdag : IsRankedDAG tail head)
    (hflow : ∀ a, 0 ≤ flow a)
    (hdiv : ∀ v, div tail head flow v = 0) :
    flow = fun _ => 0 := by
  classical
  obtain ⟨rank, hrank⟩ := hdag
  have noPositiveOutgoing :
      ∀ n : ℕ, ∀ v : V, rank v = n →
        ¬ ∃ a, tail a = v ∧ 0 < flow a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro v hv hout
        obtain ⟨incoming, hinHead, hinPos⟩ :=
          exists_positive_incoming_of_outgoing tail head hflow
            (by rw [hdiv]) hout
        let u := tail incoming
        have hurank : rank u < n := by
          dsimp [u]
          rw [← hv]
          have h := hrank incoming
          rw [hinHead] at h
          exact h
        exact ih (rank u) hurank u rfl
          ⟨incoming, rfl, hinPos⟩
  funext a
  have hnotPos :
      ¬ 0 < flow a := by
    intro hpos
    exact noPositiveOutgoing (rank (tail a)) (tail a) rfl
      ⟨a, rfl, hpos⟩
  have := hflow a
  omega

end Msverify
