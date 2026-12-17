/-
# SSUF.lean — exact finite single-source flow model

This module supplies the common graph, path, fractional-flow, routing, and
load definitions used by the Stage 0 graph theorems.  A DAG is represented
by a topological rank certificate; a directed path stores its actual arc
list, including parallel-arc identity.
-/
import Msverify.Shared.IntegralTransshipment
import Mathlib.Data.Fintype.List

namespace Msverify

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
variable [DecidableEq V]
variable [DecidableEq A]
variable (tail head : A → V)

/-- A finite directed multigraph is acyclic when it is supplied with a
strictly increasing vertex rank on every arc. -/
def IsRankedDAG : Prop :=
  ∃ rank : V → ℕ, ∀ a, rank (tail a) < rank (head a)

/-- Flow contributed by a list of arcs, counting multiplicity. -/
def arcListFlow : List A → A → ℤ
  | [], _ => 0
  | a :: rest, b => arcListFlow rest b + if b = a then 1 else 0

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem arcListFlow_cons (a : A) (rest : List A) :
    arcListFlow (a :: rest) = addOnArc (arcListFlow rest) a 1 := by
  funext b
  simp [arcListFlow, addOnArc]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem arcListFlow_eq_indicator {arcs : List A} (hnodup : arcs.Nodup)
    (a : A) :
    arcListFlow arcs a = if a ∈ arcs then 1 else 0 := by
  induction arcs with
  | nil => simp [arcListFlow]
  | cons b rest ih =>
      have hb := (List.nodup_cons.mp hnodup).1
      have hrest := (List.nodup_cons.mp hnodup).2
      rw [arcListFlow]
      rw [ih hrest]
      by_cases hab : a = b
      · subst a
        simp [hb]
      · simp [hab]

/-- An actual simple directed path, represented by its arc list. -/
structure DirectedPath (s t : V) where
  arcs : List A
  arcs_ne_nil : arcs ≠ []
  arc_nodup : arcs.Nodup
  start_eq : tail (arcs.head arcs_ne_nil) = s
  end_eq : head (arcs.getLast arcs_ne_nil) = t
  chain : arcs.IsChain (fun a b => head a = tail b)
  vertex_nodup : (s :: arcs.map head).Nodup

namespace DirectedPath

variable {tail head}

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
@[ext]
theorem ext {s t : V} {p q : DirectedPath tail head s t}
    (h : p.arcs = q.arcs) : p = q := by
  cases p
  cases q
  simp_all

noncomputable instance finite {s t : V} :
    Finite (DirectedPath tail head s t) := by
  let encode :
      DirectedPath tail head s t → {l : List A // l.Nodup} :=
    fun p => ⟨p.arcs, p.arc_nodup⟩
  exact Finite.of_injective encode (fun _ _ h => ext (congrArg Subtype.val h))

noncomputable instance fintype {s t : V} :
    Fintype (DirectedPath tail head s t) :=
  Fintype.ofFinite _

/-- Integer path indicator. -/
def flow {s t : V} (p : DirectedPath tail head s t) : A → ℤ :=
  arcListFlow p.arcs

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem flow_eq_zero_or_one {s t : V}
    (p : DirectedPath tail head s t) (a : A) :
    p.flow a = 0 ∨ p.flow a = 1 := by
  rw [flow, arcListFlow_eq_indicator p.arc_nodup]
  split_ifs <;> simp

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem flow_eq_one_iff_mem {s t : V}
    (p : DirectedPath tail head s t) (a : A) :
    p.flow a = 1 ↔ a ∈ p.arcs := by
  rw [flow, arcListFlow_eq_indicator p.arc_nodup]
  split_ifs <;> simp_all

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem flow_eq_zero_iff_not_mem {s t : V}
    (p : DirectedPath tail head s t) (a : A) :
    p.flow a = 0 ↔ a ∉ p.arcs := by
  rw [flow, arcListFlow_eq_indicator p.arc_nodup]
  split_ifs <;> simp_all

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem flow_nonneg {s t : V}
    (p : DirectedPath tail head s t) (a : A) :
    0 ≤ p.flow a := by
  rcases p.flow_eq_zero_or_one a with h | h <;> omega

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem flow_le_one {s t : V}
    (p : DirectedPath tail head s t) (a : A) :
    p.flow a ≤ 1 := by
  rcases p.flow_eq_zero_or_one a with h | h <;> omega

end DirectedPath

omit [Fintype V] in
theorem div_arcListFlow (arcs : List A) (v : V) :
    div tail head (arcListFlow arcs) v =
      (arcs.map
        (fun a => endpointBalance (tail a) (head a) 1 v)).sum := by
  induction arcs with
  | nil =>
      simp [arcListFlow, div]
  | cons a rest ih =>
      rw [arcListFlow_cons, div_addOnArc, ih]
      rw [forward_arc_delta]
      simp [add_comm]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem endpointBalance_chain
    {arcs : List A} (hne : arcs ≠ [])
    (hchain : arcs.IsChain (fun a b => head a = tail b))
    (v : V) :
    (arcs.map
      (fun a => endpointBalance (tail a) (head a) 1 v)).sum =
        endpointBalance
          (tail (arcs.head hne))
          (head (arcs.getLast hne)) 1 v := by
  induction arcs using List.twoStepInduction with
  | nil =>
      exact (hne rfl).elim
  | singleton a =>
      simp
  | cons_cons a b rest _ ih_cons =>
      have hab : head a = tail b := hchain.rel
      have htail :
          (b :: rest).IsChain (fun a b => head a = tail b) :=
        hchain.tail
      have hrestne : b :: rest ≠ [] := by simp
      rw [List.map_cons, List.sum_cons]
      rw [ih_cons b hrestne htail]
      rw [hab]
      have htrans :=
        endpointBalance_trans
          (tail a) (tail b)
          (head ((b :: rest).getLast hrestne)) v
      simpa [add_comm] using htrans

omit [Fintype V] in
/-- The stored path indicator has exactly one unit of divergence from its
source to its terminal. -/
theorem DirectedPath.div_flow {s t : V}
    (p : DirectedPath tail head s t) (v : V) :
    div tail head p.flow v = endpointBalance s t 1 v := by
  rw [DirectedPath.flow, div_arcListFlow]
  calc
    (p.arcs.map
      (fun a => endpointBalance (tail a) (head a) 1 v)).sum =
        endpointBalance
          (tail (p.arcs.head p.arcs_ne_nil))
          (head (p.arcs.getLast p.arcs_ne_nil)) 1 v :=
      endpointBalance_chain tail head p.arcs_ne_nil p.chain v
    _ = endpointBalance s t 1 v := by
      rw [p.start_eq, p.end_eq]

/-- Real-valued endpoint balance. -/
def realEndpointBalance (s t : V) (z : ℝ) (v : V) : ℝ :=
  (if v = s then z else 0) - if v = t then z else 0

omit [Fintype V] [DecidableEq A] in
/-- Divergence commutes with casting an integer arc function to the reals. -/
theorem div_intCast (f : A → ℤ) (v : V) :
    div tail head (fun a => (f a : ℝ)) v =
      (div (M := ℤ) tail head f v : ℝ) := by
  simp [div]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem endpointBalance_one_cast (s t v : V) :
    (endpointBalance s t 1 v : ℝ) = realEndpointBalance s t 1 v := by
  unfold endpointBalance realEndpointBalance
  split_ifs <;> norm_num

omit [Fintype V] in
/-- The real indicator of a stored path has unit endpoint divergence. -/
theorem DirectedPath.real_div_flow {s t : V}
    (p : DirectedPath tail head s t) (v : V) :
    div tail head (fun a => (p.flow a : ℝ)) v =
      realEndpointBalance s t 1 v := by
  rw [div_intCast, p.div_flow, endpointBalance_one_cast]

omit [Fintype V] in
/-- Scaling a path indicator by `z` scales its endpoint divergence. -/
theorem DirectedPath.real_div_smul {s t : V}
    (p : DirectedPath tail head s t) (z : ℝ) (v : V) :
    div tail head (fun a => z * (p.flow a : ℝ)) v =
      realEndpointBalance s t z v := by
  calc
    div tail head (fun a => z * (p.flow a : ℝ)) v =
        z * div tail head (fun a => (p.flow a : ℝ)) v := by
      unfold div
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_sub]
    _ = z * realEndpointBalance s t 1 v := by
      rw [p.real_div_flow]
    _ = realEndpointBalance s t z v := by
      unfold realEndpointBalance
      split_ifs <;> ring

/-- Aggregate divergence of single-source demands, allowing coincident
terminals by summing their endpoint balances. -/
def multiflowBalance (s : V) (terminal : I → V)
    (demand : I → ℝ) (v : V) : ℝ :=
  ∑ i, realEndpointBalance s (terminal i) (demand i) v

/-- Integer counterpart of `multiflowBalance`. -/
def intMultiflowBalance (s : V) (terminal : I → V)
    (demand : I → ℤ) (v : V) : ℤ :=
  ∑ i, endpointBalance s (terminal i) (demand i) v

/-- A nonnegative integral aggregate flow satisfying integer
single-source demands. -/
def IntegralMultiflow (s : V) (terminal : I → V)
    (demand : I → ℤ) (x : A → ℤ) : Prop :=
  (∀ a, 0 ≤ x a) ∧
    ∀ v, div tail head x v = intMultiflowBalance s terminal demand v

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem intMultiflowBalance_nonpos_of_ne_source
    {s : V} {terminal : I → V} {demand : I → ℤ}
    (hdemand : ∀ i, 0 ≤ demand i)
    {v : V} (hvs : v ≠ s) :
    intMultiflowBalance s terminal demand v ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  unfold endpointBalance
  simp [hvs]
  split_ifs <;> simp [hdemand i]

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem intMultiflowBalance_terminal_neg
    {s : V} {terminal : I → V} {demand : I → ℤ}
    (hdemand : ∀ i, 0 ≤ demand i)
    (hpositive : ∀ i, 0 < demand i)
    (hterminal : ∀ i, terminal i ≠ s)
    (i : I) :
    intMultiflowBalance s terminal demand (terminal i) < 0 := by
  classical
  have hterm :
      endpointBalance s (terminal i) (demand i) (terminal i) =
        -demand i := by
    unfold endpointBalance
    simp [hterminal i]
  have hsumOther :
      (∑ j ∈ (Finset.univ.erase i),
        endpointBalance s (terminal j) (demand j) (terminal i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    unfold endpointBalance
    simp [hterminal i]
    split_ifs <;> simp [hdemand j]
  rw [intMultiflowBalance]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hterm]
  linarith [hpositive i]

omit [Fintype A] [DecidableEq A] in
theorem intMultiflowBalance_sum
    (s : V) (terminal : I → V) (demand : I → ℤ) :
    ∑ v, intMultiflowBalance s terminal demand v = 0 := by
  classical
  simp_rw [intMultiflowBalance]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  unfold endpointBalance
  rw [Finset.sum_sub_distrib]
  simp

/-- A nonnegative aggregate fractional flow satisfying every demand in the
single-source divergence sense. -/
def FractionalMultiflow (s : V) (terminal : I → V)
    (demand : I → ℝ) (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧
    ∀ v, div tail head x v = multiflowBalance s terminal demand v

/-- One actual source-terminal path for every commodity. -/
abbrev Routing (s : V) (terminal : I → V) :=
  ∀ i, DirectedPath tail head s (terminal i)

/-- Aggregate load of an unsplittable routing. -/
def routingLoad (demand : I → ℝ)
    {s : V} {terminal : I → V}
    (route : Routing tail head s terminal) (a : A) : ℝ :=
  ∑ i, demand i * (route i).flow a

/-- Integer aggregate load of a routing with integer demands. -/
def intRoutingLoad (demand : I → ℤ)
    {s : V} {terminal : I → V}
    (route : Routing tail head s terminal) (a : A) : ℤ :=
  ∑ i, demand i * (route i).flow a

theorem cast_intRoutingLoad
    (demand : I → ℤ)
    {s : V} {terminal : I → V}
    (route : Routing tail head s terminal) (a : A) :
    (intRoutingLoad tail head demand route a : ℝ) =
      routingLoad tail head (fun i => (demand i : ℝ)) route a := by
  rw [intRoutingLoad, routingLoad]
  push_cast
  rfl

omit [Fintype V] [DecidableEq A] in
theorem div_fintype_sum (f : I → A → ℝ) (v : V) :
    div tail head (fun a => ∑ i, f i a) v =
      ∑ i, div tail head (f i) v := by
  classical
  unfold div
  rw [Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_comm]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem routingLoad_nonneg
    {s : V} {terminal : I → V} {demand : I → ℝ}
    (hdemand : ∀ i, 0 ≤ demand i)
    (route : Routing tail head s terminal) (a : A) :
    0 ≤ routingLoad tail head demand route a := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hdemand i)
  exact_mod_cast (route i).flow_nonneg a

omit [Fintype V] in
theorem div_routingLoad
    {s : V} {terminal : I → V} (demand : I → ℝ)
    (route : Routing tail head s terminal) (v : V) :
    div tail head (routingLoad tail head demand route) v =
      multiflowBalance s terminal demand v := by
  classical
  calc
    div tail head (routingLoad tail head demand route) v =
        ∑ i, div tail head
          (fun a => demand i * ((route i).flow a : ℝ)) v := by
      exact div_fintype_sum tail head
        (fun i a => demand i * ((route i).flow a : ℝ)) v
    _ = multiflowBalance s terminal demand v := by
      apply Finset.sum_congr rfl
      intro i _
      exact DirectedPath.real_div_smul tail head (route i) (demand i) v

omit [Fintype V] in
/-- Every nonnegative-demand routing is itself a feasible fractional
multiflow, now with all commodities unsplittable. -/
theorem routingLoad_is_fractional
    {s : V} {terminal : I → V} {demand : I → ℝ}
    (hdemand : ∀ i, 0 ≤ demand i)
    (route : Routing tail head s terminal) :
    FractionalMultiflow tail head s terminal demand
      (routingLoad tail head demand route) := by
  exact ⟨routingLoad_nonneg tail head hdemand route,
    div_routingLoad tail head demand route⟩

end Msverify
