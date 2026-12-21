/-
# SpliceDAG.lean — the actual transition DAG for B09

`SpliceEquivalence.lean` proves that the start/transition/end language of a
splice-closed ordered path system contains exactly its original labelled
paths.  This module realizes that language as an honest finite ranked DAG,
classifies every actual directed source--terminal path in it, and transfers
the full discrepancy statement in both directions.
-/
import Msverify.EstablishedBounds.SpliceEquivalence
import Msverify.Foundations.RealDecomposition
import Msverify.Question

namespace Msverify.EstablishedBounds.Splice

open OrderedPathSystem

namespace TransitionDAG

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq E]
variable (S : OrderedPathSystem E I)

/-- Vertices in the transition-DAG construction. -/
inductive Vertex (E I : Type*)
  | source
  | before (e : E)
  | after (e : E)
  | terminal (i : I)
  deriving Fintype

noncomputable instance vertexDecidableEq :
    DecidableEq (Vertex E I) := Classical.decEq _

/-- Potential arcs.  The subtype `Arc S` below retains exactly the starts,
transitions, and terminal exits witnessed by original labelled paths. -/
inductive RawArc (E I : Type*)
  | start (e : E)
  | core (e : E)
  | step (e f : E)
  | finish (e : E) (i : I)
  deriving Fintype

noncomputable instance rawArcDecidableEq :
    DecidableEq (RawArc E I) := Classical.decEq _

def Starts (e : E) : Prop :=
  ∃ i, ∃ P : S.Route i, ∃ rest, P.1 = e :: rest

def Steps (e f : E) : Prop :=
  ∃ i, ∃ P : S.Route i, ∃ pre post,
    P.1 = pre ++ e :: f :: post

def Finishes (e : E) (j : I) : Prop :=
  ∃ P : S.Route j, ∃ pre, P.1 = pre ++ [e]

def Allowed : RawArc E I → Prop
  | .start e => Starts S e
  | .core _ => True
  | .step e f => Steps S e f
  | .finish e j => Finishes S e j

/-- Actual finite arc type of the constructed DAG. -/
abbrev Arc := {a : RawArc E I // Allowed S a}

noncomputable instance arcDecidableEq : DecidableEq (Arc S) :=
  Classical.decEq _

noncomputable instance arcFintype : Fintype (Arc S) :=
  Fintype.ofFinite _

def tail : Arc S → Vertex E I
  | ⟨.start _, _⟩ => .source
  | ⟨.core e, _⟩ => .before e
  | ⟨.step e _, _⟩ => .after e
  | ⟨.finish e _, _⟩ => .after e

def head : Arc S → Vertex E I
  | ⟨.start e, _⟩ => .before e
  | ⟨.core e, _⟩ => .after e
  | ⟨.step _ f, _⟩ => .before f
  | ⟨.finish _ j, _⟩ => .terminal j

noncomputable def coreArc (e : E) : Arc S :=
  ⟨.core e, trivial⟩

def maxPosition : ℕ :=
  Finset.univ.sup S.position

def rank : Vertex E I → ℕ
  | .source => 0
  | .before e => 2 * S.position e + 1
  | .after e => 2 * S.position e + 2
  | .terminal _ => 2 * maxPosition S + 3

/-- Consecutive elements of a stored ordered path have increasing
positions. -/
theorem position_lt_of_steps {e f : E}
    (h : Steps S e f) :
    S.position e < S.position f := by
  obtain ⟨i, P, pre, post, hP⟩ := h
  have hpw := S.path_ordered i P.1 P.2
  rw [hP] at hpw
  let ie : Fin (pre ++ e :: f :: post).length :=
    ⟨pre.length, by simp⟩
  let jf : Fin (pre ++ e :: f :: post).length :=
    ⟨pre.length + 1, by simp⟩
  have hij : ie < jf := by
    simp [ie, jf]
  have hrel := hpw.rel_get_of_lt hij
  simpa [ie, jf] using hrel

theorem position_le_max (e : E) :
    S.position e ≤ maxPosition S :=
  Finset.le_sup (f := S.position) (Finset.mem_univ e)

/-- The displayed rank strictly increases on every constructed arc. -/
theorem rank_increases :
    ∀ a, rank S (tail S a) < rank S (head S a) := by
  rintro ⟨a, ha⟩
  cases a with
  | start e =>
      simp [tail, head, rank]
  | core e =>
      simp [tail, head, rank]
  | step e f =>
      have hef := position_lt_of_steps S ha
      simp only [tail, head, rank]
      omega
  | finish e j =>
      have he := position_le_max S e
      simp only [tail, head, rank]
      omega

/-- The constructed graph is an actual finite DAG. -/
theorem isRankedDAG : IsRankedDAG (tail S) (head S) :=
  ⟨rank S, rank_increases S⟩

/-- Raw arc list corresponding to the suffix beginning at `e`. -/
def rawBody (_S : OrderedPathSystem E I) (j : I) :
    E → List E → List (RawArc E I)
  | e, [] => [.core e, .finish e j]
  | e, f :: rest => .core e :: .step e f :: rawBody _S j f rest

/-- Raw arc list corresponding to a nonempty projected route. -/
def rawRoute (_S : OrderedPathSystem E I) (j : I) :
    List E → List (RawArc E I)
  | [] => []
  | e :: rest => .start e :: rawBody _S j e rest

/-- Lift a list of raw arcs whose members are all allowed to the actual
arc subtype. -/
noncomputable def liftAllowed :
    (arcs : List (RawArc E I)) →
      (∀ a ∈ arcs, Allowed S a) → List (Arc S)
  | [], _ => []
  | a :: rest, h =>
      ⟨a, h a (by simp)⟩ ::
        liftAllowed rest (fun b hb => h b (by simp [hb]))

@[simp] theorem liftAllowed_map_val
    (arcs : List (RawArc E I))
    (h : ∀ a ∈ arcs, Allowed S a) :
    (liftAllowed S arcs h).map Subtype.val = arcs := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
      simp [liftAllowed, ih]

/-- Induction-friendly form of the generated-suffix allowance lemma. -/
theorem rawBody_allowed_of_backGenerated_aux
    {j : I} {path : List E}
    (h : S.BackGenerated j path) :
    ∀ e rest, path = e :: rest →
      ∀ a ∈ rawBody S j e rest, Allowed S a := by
  induction h with
  | last e Q pre hQ heq =>
      intro e' rest' hshape
      cases hshape
      intro a ha
      simp [rawBody] at ha
      rcases ha with rfl | rfl
      · trivial
      · exact ⟨⟨Q, hQ⟩, pre, heq⟩
  | cons e f rest back i W pre post hW heq ih =>
      intro e' rest' hshape
      cases hshape
      intro a ha
      simp only [rawBody, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · trivial
      · exact ⟨i, ⟨W, hW⟩, pre, post, heq⟩
      · exact ih f rest rfl a ha

/-- A generated suffix supplies exactly the allowed core/step/finish arcs
of its raw body. -/
theorem rawBody_allowed_of_backGenerated
    {j : I} {e : E} {rest : List E}
    (h : S.BackGenerated j (e :: rest)) :
    ∀ a ∈ rawBody S j e rest, Allowed S a :=
  rawBody_allowed_of_backGenerated_aux S h e rest rfl

/-- Every raw arc of a generated source--terminal route is allowed. -/
theorem rawRoute_allowed_of_generated
    {j : I} {path : List E}
    (h : S.Generated j path) :
    ∀ a ∈ rawRoute S j path, Allowed S a := by
  obtain ⟨hback, e, rest, hpath, i, W, suffix, hW, hstart⟩ := h
  subst path
  intro a ha
  simp only [rawRoute, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact ⟨i, ⟨W, hW⟩, suffix, hstart⟩
  · exact rawBody_allowed_of_backGenerated S hback a ha

/-- Canonical actual arc list of a generated route. -/
noncomputable def routeArcs
    (j : I) (path : List E) (h : S.Generated j path) :
    List (Arc S) :=
  liftAllowed S (rawRoute S j path)
    (rawRoute_allowed_of_generated S h)

@[simp] theorem routeArcs_map_val
    (j : I) (path : List E) (h : S.Generated j path) :
    (routeArcs S j path h).map Subtype.val = rawRoute S j path :=
  liftAllowed_map_val S _ _

/-- The canonical raw body is a walk from the before-vertex of its first
element to the requested terminal. -/
theorem routeBody_walk
    (j : I) (e : E) (rest : List E)
    (hallowed : ∀ a ∈ rawBody S j e rest, Allowed S a) :
    ArcWalk (tail S) (head S) (Vertex.before e) (Vertex.terminal j)
      (liftAllowed S (rawBody S j e rest) hallowed) := by
  induction rest generalizing e with
  | nil =>
      simp [rawBody, liftAllowed, ArcWalk, tail, head]
  | cons f rest ih =>
      simp only [rawBody] at hallowed ⊢
      simp only [liftAllowed, ArcWalk, tail, head]
      exact ⟨trivial, trivial, ih f
        (fun a ha => hallowed a (by simp [ha]))⟩

/-- The canonical raw route is a source--terminal walk. -/
theorem route_walk
    (j : I) (path : List E) (h : S.Generated j path) :
    ArcWalk (tail S) (head S) Vertex.source (Vertex.terminal j)
      (routeArcs S j path h) := by
  obtain ⟨e, rest, rfl⟩ :=
    List.exists_cons_of_ne_nil
      (S.path_ne_nil j path (S.generated_iff_mem j path |>.1 h))
  simp only [routeArcs, rawRoute, liftAllowed, ArcWalk, tail, head]
  exact ⟨trivial, routeBody_walk S j e rest
    (fun a ha => by
      apply rawRoute_allowed_of_generated S h a
      simp only [rawRoute, List.mem_cons]
      exact Or.inr ha)⟩

/-- Canonical generated route as a genuine simple directed path. -/
noncomputable def directedRoute
    (j : I) (path : List E) (h : S.Generated j path) :
    DirectedPath (tail S) (head S) Vertex.source (Vertex.terminal j) :=
  directedPathOfArcWalk (tail S) (head S) (rank S)
    (rank_increases S)
    (routeArcs S j path h)
    (by
      obtain ⟨e, rest, rfl⟩ :=
        List.exists_cons_of_ne_nil
          (S.path_ne_nil j path (S.generated_iff_mem j path |>.1 h))
      simp [routeArcs, rawRoute, liftAllowed])
    (route_walk S j path h)

@[simp] theorem directedRoute_arcs
    (j : I) (path : List E) (h : S.Generated j path) :
    (directedRoute S j path h).arcs = routeArcs S j path h := rfl

/-- No constructed arc leaves a terminal vertex. -/
theorem no_arc_from_terminal (j : I) (a : Arc S) :
    tail S a ≠ Vertex.terminal j := by
  rintro h
  rcases a with ⟨a, ha⟩
  cases a <;> simp [tail] at h

/-- A walk beginning at a terminal is necessarily empty and has the same
terminal as its endpoint. -/
theorem walk_from_terminal
    (i j : I) (arcs : List (Arc S))
    (hwalk : ArcWalk (tail S) (head S)
      (Vertex.terminal i) (Vertex.terminal j) arcs) :
    arcs = [] ∧ i = j := by
  cases arcs with
  | nil =>
      constructor
      · rfl
      · simp only [ArcWalk] at hwalk
        exact Vertex.terminal.inj hwalk
  | cons a rest =>
      exact (no_arc_from_terminal S i a hwalk.1).elim

/-- Bounded induction classifying the forced core/transition/exit pattern
of every walk starting immediately before a core arc. -/
theorem walk_before_shape_aux
    (j : I) :
    ∀ n (arcs : List (Arc S)) (e : E),
      arcs.length ≤ n →
      ArcWalk (tail S) (head S)
        (Vertex.before e) (Vertex.terminal j) arcs →
      ∃ rest,
        S.BackGenerated j (e :: rest) ∧
        arcs.map Subtype.val = rawBody S j e rest := by
  intro n
  induction n with
  | zero =>
      intro arcs e hlen hwalk
      cases arcs with
      | nil => simp [ArcWalk] at hwalk
      | cons a rest => simp at hlen
  | succ n ih =>
      intro arcs e hlen hwalk
      cases arcs with
      | nil =>
          simp [ArcWalk] at hwalk
      | cons a restArcs =>
          have hatail := hwalk.1
          have hawalk := hwalk.2
          rcases a with ⟨raw, hallowed⟩
          cases raw with
          | start g =>
              simp [tail] at hatail
          | step g f =>
              simp [tail] at hatail
          | finish g i =>
              simp [tail] at hatail
          | core g =>
              have hge : g = e := by
                simpa [tail] using Vertex.before.inj hatail
              subst g
              cases restArcs with
              | nil =>
                  simp [ArcWalk, head] at hawalk
              | cons b more =>
                  have hbtail := hawalk.1
                  have hbwalk := hawalk.2
                  rcases b with ⟨braw, ballowed⟩
                  cases braw with
                  | start g =>
                      simp [tail, head] at hbtail
                  | core g =>
                      simp [tail, head] at hbtail
                  | step g f =>
                      have hge : g = e := by
                        simpa [tail] using Vertex.after.inj hbtail
                      subst g
                      have hmore : more.length ≤ n := by
                        simp only [List.length_cons] at hlen
                        omega
                      obtain ⟨suffix, hback, hmap⟩ :=
                        ih more f hmore hbwalk
                      refine ⟨f :: suffix, ?_, ?_⟩
                      · obtain ⟨i, P, pre, post, hP⟩ := ballowed
                        exact .cons e f suffix hback i P.1 pre post P.2 hP
                      · simp [rawBody, hmap]
                  | finish g i =>
                      have hge : g = e := by
                        simpa [tail] using Vertex.after.inj hbtail
                      subst g
                      obtain ⟨hmore, hij⟩ :=
                        walk_from_terminal S i j more hbwalk
                      subst more
                      subst i
                      obtain ⟨P, pre, hP⟩ := ballowed
                      refine ⟨[], ?_, ?_⟩
                      · exact .last e P.1 pre P.2 hP
                      · simp [rawBody]

/-- Every before-to-terminal walk has exactly one generated projected
suffix. -/
theorem walk_before_shape
    (j : I) (e : E) (arcs : List (Arc S))
    (hwalk : ArcWalk (tail S) (head S)
      (Vertex.before e) (Vertex.terminal j) arcs) :
    ∃ rest,
      S.BackGenerated j (e :: rest) ∧
      arcs.map Subtype.val = rawBody S j e rest :=
  walk_before_shape_aux S j arcs.length arcs e le_rfl hwalk

/-- Every actual source--terminal walk projects to a generated labelled
route; no other raw path shape is possible. -/
theorem walk_source_shape
    (j : I) (arcs : List (Arc S))
    (hwalk : ArcWalk (tail S) (head S)
      Vertex.source (Vertex.terminal j) arcs) :
    ∃ path,
      S.Generated j path ∧
      arcs.map Subtype.val = rawRoute S j path := by
  cases arcs with
  | nil =>
      simp [ArcWalk] at hwalk
  | cons a restArcs =>
      have hatail := hwalk.1
      have hawalk := hwalk.2
      rcases a with ⟨raw, hallowed⟩
      cases raw with
      | core e =>
          simp [tail] at hatail
      | step e f =>
          simp [tail] at hatail
      | finish e i =>
          simp [tail] at hatail
      | start e =>
          obtain ⟨suffix, hback, hmap⟩ :=
            walk_before_shape S j e restArcs hawalk
          obtain ⟨i, P, tailP, hP⟩ := hallowed
          refine ⟨e :: suffix, ?_, ?_⟩
          · exact ⟨hback, e, suffix, rfl,
              i, P.1, tailP, P.2, hP⟩
          · simp [rawRoute, hmap]

/-- Classification of every genuine directed path in the transition DAG. -/
theorem directedPath_classified
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j)) :
    ∃ path,
      S.Generated j path ∧
      p.arcs.map Subtype.val = rawRoute S j path :=
  walk_source_shape S j p.arcs
    (directedPath_to_arcWalk (tail S) (head S) p)

/-- Retain exactly the shared core coordinates from a raw transition-DAG
arc list. -/
def rawCoreProjection : List (RawArc E I) → List E
  | [] => []
  | .core e :: rest => e :: rawCoreProjection rest
  | _ :: rest => rawCoreProjection rest

@[simp] theorem rawCoreProjection_rawBody
    (j : I) (e : E) (rest : List E) :
    rawCoreProjection (rawBody S j e rest) = e :: rest := by
  induction rest generalizing e with
  | nil => simp [rawBody, rawCoreProjection]
  | cons f rest ih =>
      simp [rawBody, rawCoreProjection, ih]

@[simp] theorem rawCoreProjection_rawRoute
    (j : I) (path : List E) :
    rawCoreProjection (rawRoute S j path) = path := by
  cases path with
  | nil => rfl
  | cons e rest =>
      simp [rawRoute, rawCoreProjection]

omit [Fintype E] [Fintype I] [DecidableEq E] in
theorem rawCore_mem_projection_iff
    (e : E) (arcs : List (RawArc E I)) :
    e ∈ rawCoreProjection arcs ↔ RawArc.core e ∈ arcs := by
  induction arcs with
  | nil => simp [rawCoreProjection]
  | cons a rest ih =>
      cases a <;> simp [rawCoreProjection, ih]

theorem rawCore_mem_rawRoute_iff
    (j : I) (path : List E) (e : E) :
    RawArc.core e ∈ rawRoute S j path ↔ e ∈ path := by
  rw [← rawCore_mem_projection_iff]
  simp

theorem rawRoute_injective (j : I) :
    Function.Injective (rawRoute S j) := by
  intro p q hpq
  have := congrArg rawCoreProjection hpq
  simpa using this

/-- Chosen projected route of an arbitrary actual transition-DAG path. -/
noncomputable def decodedPath
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j)) : List E :=
  Classical.choose (directedPath_classified S j p)

theorem decodedPath_generated
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j)) :
    S.Generated j (decodedPath S j p) :=
  (Classical.choose_spec (directedPath_classified S j p)).1

theorem decodedPath_raw
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j)) :
    p.arcs.map Subtype.val =
      rawRoute S j (decodedPath S j p) :=
  (Classical.choose_spec (directedPath_classified S j p)).2

/-- Actual transition-DAG paths are equivalent to the generated route
language, not merely mapped into it. -/
noncomputable def actualGeneratedEquiv (j : I) :
    DirectedPath (tail S) (head S)
        Vertex.source (Vertex.terminal j) ≃
      S.GeneratedRoute j where
  toFun p := ⟨decodedPath S j p, decodedPath_generated S j p⟩
  invFun q := directedRoute S j q.1 q.2
  left_inv := by
    intro p
    apply DirectedPath.ext
    apply (List.map_injective_iff.mpr Subtype.val_injective)
    change
      (directedRoute S j (decodedPath S j p)
        (decodedPath_generated S j p)).arcs.map Subtype.val =
          p.arcs.map Subtype.val
    calc
      (directedRoute S j (decodedPath S j p)
          (decodedPath_generated S j p)).arcs.map Subtype.val =
          rawRoute S j (decodedPath S j p) :=
            routeArcs_map_val S j _ (decodedPath_generated S j p)
      _ = p.arcs.map Subtype.val :=
        (decodedPath_raw S j p).symm
  right_inv := by
    intro q
    apply Subtype.ext
    apply rawRoute_injective S j
    symm
    calc
      rawRoute S j q.1 =
          (routeArcs S j q.1 q.2).map Subtype.val := by
            symm
            exact routeArcs_map_val S j q.1 q.2
      _ =
          (directedRoute S j q.1 q.2).arcs.map Subtype.val := rfl
      _ = rawRoute S j
          (decodedPath S j (directedRoute S j q.1 q.2)) :=
            decodedPath_raw S j _

/-- A core arc occurs on the canonical actual route exactly when its
ordered-system coordinate occurs on the projected path. -/
theorem coreArc_mem_routeArcs_iff
    (j : I) (path : List E) (h : S.Generated j path) (e : E) :
    coreArc S e ∈ routeArcs S j path h ↔ e ∈ path := by
  constructor
  · intro hmem
    have hraw :
        (coreArc S e).1 ∈
          (routeArcs S j path h).map Subtype.val :=
      List.mem_map_of_mem hmem
    rw [routeArcs_map_val] at hraw
    exact (rawCore_mem_rawRoute_iff S j path e).1 hraw
  · intro hmem
    have hraw :
        RawArc.core e ∈ rawRoute S j path :=
      (rawCore_mem_rawRoute_iff S j path e).2 hmem
    rw [← routeArcs_map_val S j path h] at hraw
    obtain ⟨a, ha, haval⟩ := List.mem_map.mp hraw
    have hae : a = coreArc S e := by
      apply Subtype.ext
      exact haval
    simpa [hae] using ha

/-- Incidence of an ordered coordinate on an actual transition-DAG path. -/
noncomputable def usesActualCore
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j))
    (e : E) : Bool :=
  listUses p.arcs (coreArc S e)

@[simp] theorem actualGeneratedEquiv_uses
    (j : I)
    (p : DirectedPath (tail S) (head S)
      Vertex.source (Vertex.terminal j))
    (e : E) :
    S.usesGeneratedRoute j (actualGeneratedEquiv S j p) e =
      usesActualCore S j p e := by
  unfold OrderedPathSystem.usesGeneratedRoute usesActualCore
  apply decide_eq_decide.mpr
  have harcs :
      p.arcs =
        routeArcs S j (decodedPath S j p)
          (decodedPath_generated S j p) := by
    apply (List.map_injective_iff.mpr Subtype.val_injective)
    rw [decodedPath_raw, routeArcs_map_val]
  rw [harcs]
  exact (coreArc_mem_routeArcs_iff S j
    (decodedPath S j p) (decodedPath_generated S j p) e).symm

end TransitionDAG

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
/-- Restrict a discrepancy theorem on a larger coordinate type to an
embedded family of coordinates. -/
theorem routeFamilyRounding_restrict
    {C : Type*}
    (Route : I → Type*) [∀ i, Fintype (Route i)]
    (usesC : ∀ i, Route i → C → Bool)
    (embed : E → C)
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ) (error : ℝ)
    (hfull : RouteFamilyRounding Route usesC demand weight error) :
    RouteFamilyRounding Route
      (fun i p e => usesC i p (embed e))
      demand weight error := by
  intro hweight
  obtain ⟨choice, hchoice⟩ := hfull hweight
  refine ⟨choice, ?_⟩
  intro e
  simpa [familyIntegralLoad, familyFractionalLoad] using hchoice (embed e)

/-- Incidence on every actual arc of a transition DAG. -/
noncomputable def transitionUsesArc
    (S : OrderedPathSystem E I)
    (j : I)
    (p : DirectedPath (TransitionDAG.tail S) (TransitionDAG.head S)
      TransitionDAG.Vertex.source (TransitionDAG.Vertex.terminal j))
    (a : TransitionDAG.Arc S) : Bool :=
  listUses p.arcs a

/-- Exact route-mixture form of Conjecture 1 on all finite ranked DAGs.
Positive demand and an attained `dmax` make `dmax` exactly the maximum
demand.  Nonempty path types are the route-level content of a positive
path-decomposed fractional flow. -/
def GraphConjecture : Prop :=
  ∀ (V A I : Type) [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (terminal : I → V),
    IsRankedDAG tail head →
    (∀ i, Nonempty (DirectedPath tail head s (terminal i))) →
    ∀ (demand : I → ℝ) (dmax : ℝ),
      (∀ i, 0 < demand i) →
      (∀ i, demand i ≤ dmax) →
      (∃ i, demand i = dmax) →
      ∀ weight,
        RouteFamilyRounding
          (fun i => DirectedPath tail head s (terminal i))
          (fun _ p a => listUses p.arcs a)
          demand weight dmax

/-- AC implies the graph conjecture by extracting the actual DAG's ordered
splice-closed path system. -/
theorem abstractConjecture_implies_graphConjecture :
    AbstractConjecture → GraphConjecture := by
  intro hAC V A I _ _ _ _ _ tail head s terminal hdag hroutes
    demand dmax hpositive hmax hattains
  let S := graphOrderedPathSystem tail head s terminal hdag hroutes
  have hsystem :
      ∀ weight,
        RouteFamilyRounding S.Route S.usesRoute
          demand weight dmax :=
    hAC A I S demand dmax hpositive hmax hattains
  exact
    (graph_iff_orderedSystemRounding tail head s terminal
      hdag hroutes demand dmax).2 hsystem

/-- It suffices to assume the path-mixture bound on the distinct
terminal graphs covered by equation (1). -/
def DistinctGraphConjecture : Prop :=
  ∀ (V A I : Type) [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (terminal : I → V),
    IsRankedDAG tail head →
    Function.Injective terminal →
    (∀ i, terminal i ≠ s) →
    (∀ i, Nonempty (DirectedPath tail head s (terminal i))) →
    ∀ (demand : I → ℝ) (dmax : ℝ),
      (∀ i, 0 < demand i) →
      (∀ i, demand i ≤ dmax) →
      (∃ i, demand i = dmax) →
      ∀ weight,
        RouteFamilyRounding
          (fun i => DirectedPath tail head s (terminal i))
          (fun _ p a => listUses p.arcs a)
          demand weight dmax

/-- Apply the distinct graph bound to a finite transition DAG.
Only the shared core coordinates need to be transferred back. -/
theorem distinctGraphConjecture_implies_abstractConjecture :
    DistinctGraphConjecture → AbstractConjecture := by
  intro hgraph E I _ _ _ S demand dmax hpositive hmax hattains
  have hroutes :
      ∀ j, Nonempty
        (DirectedPath (TransitionDAG.tail S) (TransitionDAG.head S)
          TransitionDAG.Vertex.source
          (TransitionDAG.Vertex.terminal j)) := by
    intro j
    obtain ⟨path, hpath⟩ := S.paths_nonempty j
    have hgen := (S.generated_iff_mem j path).2 hpath
    exact ⟨TransitionDAG.directedRoute S j path hgen⟩
  have hall :
      ∀ weight,
        RouteFamilyRounding
          (fun j => DirectedPath
            (TransitionDAG.tail S) (TransitionDAG.head S)
            TransitionDAG.Vertex.source
            (TransitionDAG.Vertex.terminal j))
          (fun _ p a => listUses p.arcs a)
          demand weight dmax := by
    exact hgraph
      (TransitionDAG.Vertex E I) (TransitionDAG.Arc S) I
      (TransitionDAG.tail S) (TransitionDAG.head S)
      TransitionDAG.Vertex.source TransitionDAG.Vertex.terminal
      (TransitionDAG.isRankedDAG S)
      (fun _ _ h => by cases h; rfl)
      (fun _ h => by cases h) hroutes
      demand dmax hpositive hmax hattains
  have hcore :
      ∀ weight,
        RouteFamilyRounding
          (fun j => DirectedPath
            (TransitionDAG.tail S) (TransitionDAG.head S)
            TransitionDAG.Vertex.source
            (TransitionDAG.Vertex.terminal j))
          (TransitionDAG.usesActualCore S)
          demand weight dmax := by
    intro weight
    change
      RouteFamilyRounding
        (fun j => DirectedPath
          (TransitionDAG.tail S) (TransitionDAG.head S)
          TransitionDAG.Vertex.source
          (TransitionDAG.Vertex.terminal j))
        (fun _ p e => listUses p.arcs (TransitionDAG.coreArc S e))
        demand weight dmax
    exact
      routeFamilyRounding_restrict
        (fun j => DirectedPath
          (TransitionDAG.tail S) (TransitionDAG.head S)
          TransitionDAG.Vertex.source
          (TransitionDAG.Vertex.terminal j))
        (fun _ p a => listUses p.arcs a)
        (TransitionDAG.coreArc S)
        demand weight dmax (hall weight)
  have hgenerated :
      ∀ weight,
        RouteFamilyRounding
          S.GeneratedRoute S.usesGeneratedRoute
          demand weight dmax := by
    exact
      (routeFamilyRounding_equiv
        (fun j => DirectedPath
          (TransitionDAG.tail S) (TransitionDAG.head S)
          TransitionDAG.Vertex.source
          (TransitionDAG.Vertex.terminal j))
        S.GeneratedRoute
        (TransitionDAG.usesActualCore S)
        S.usesGeneratedRoute
        (TransitionDAG.actualGeneratedEquiv S)
        (TransitionDAG.actualGeneratedEquiv_uses S)
        demand dmax).1 hcore
  exact
    (original_iff_transitionDAGRounding S demand dmax).2 hgenerated

theorem graphConjecture_implies_abstractConjecture :
    GraphConjecture → AbstractConjecture := by
  intro h
  apply distinctGraphConjecture_implies_abstractConjecture
  intro V A I _ _ _ _ _ tail head s terminal hdag _ _
  exact h V A I tail head s terminal hdag

/-- B09 at the level of path mixtures. -/
theorem abstractConjecture_iff_graphConjecture :
    AbstractConjecture ↔ GraphConjecture :=
  ⟨abstractConjecture_implies_graphConjecture,
    graphConjecture_implies_abstractConjecture⟩

/-! ### From per-label probabilities to equation (1) and back -/

section Conversion

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I]
variable [DecidableEq V] [DecidableEq A] (tail head : A → V)
variable {s : V} {t : I → V} {d : I → ℝ}

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem pathUse (v : V) (p : DirectedPath tail head s v) (a : A) :
    (if listUses p.arcs a then (1 : ℝ) else 0) = (p.flow a : ℝ) := by
  by_cases h : a ∈ p.arcs
  · simp [listUses, h, (p.flow_eq_one_iff_mem a).mpr h]
  · simp [listUses, h, (p.flow_eq_zero_iff_not_mem a).mpr h]

omit [Fintype V] [DecidableEq V] in
theorem familyIntegral_eq (r : Routing tail head s t) (a : A) :
    familyIntegralLoad (fun i => DirectedPath tail head s (t i))
        (fun _ p b => listUses p.arcs b) d r a =
      routingLoad tail head d r a := by
  unfold familyIntegralLoad routingLoad
  simp_rw [pathUse tail head]

omit [Fintype V] in
theorem fractional_of_mixture
    {w : ∀ i, DirectedPath tail head s (t i) → ℝ}
    (hd : ∀ i, 0 < d i)
    (hw : FamilyWeights (fun i => DirectedPath tail head s (t i)) w) :
    FractionalMultiflow tail head s t d
      (familyFractionalLoad (fun i => DirectedPath tail head s (t i))
        (fun _ p a => listUses p.arcs a) d w) := by
  let flow : I → A → ℝ := fun i a =>
    ∑ p, d i * w i p * (p.flow a : ℝ)
  apply fractionalMultiflow_of_pathDecomposition tail head (commodity := flow)
  · intro i
    exact ⟨fun p => d i * w i p, fun p => mul_nonneg (hd i).le (hw.1 i p),
      by rw [← Finset.mul_sum, hw.2, mul_one], fun _ => rfl⟩
  · intro a
    unfold familyFractionalLoad
    simp_rw [pathUse tail head, Finset.mul_sum, ← mul_assoc]
    rfl

theorem mixture_of_fractional
    {x : A → ℝ} (hdag : IsRankedDAG tail head) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow tail head s t d x) :
    ∃ w : ∀ i, DirectedPath tail head s (t i) → ℝ,
      FamilyWeights (fun i => DirectedPath tail head s (t i)) w ∧
      ∀ a, familyFractionalLoad (fun i => DirectedPath tail head s (t i))
        (fun _ p b => listUses p.arcs b) d w a = x a := by
  obtain ⟨g, hg, hsum⟩ := hx.exists_pathDecomposition tail head hdag ht (fun i => (hd i).le)
  choose z hz hmass hload using hg
  refine ⟨fun i p => z i p / d i, ⟨?_, ?_⟩, ?_⟩
  · exact fun i p => div_nonneg (hz i p) (hd i).le
  · intro i
    rw [← Finset.sum_div, hmass]
    exact div_self (hd i).ne'
  · intro a
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hload, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [pathUse tail head, ← mul_assoc, mul_div_cancel₀ _ (hd i).ne']

end Conversion

private theorem at_card (h : C1.ConjectureOne) (n : ℕ) [NeZero n] : C1.At n := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact h n

/-- Equation (1) suffices on the constructed graph even though its
labels have an arbitrary finite type. -/
theorem conjectureOne_implies_distinctGraphConjecture
    (h : C1.ConjectureOne) : DistinctGraphConjecture := by
  intro V A I _ _ _ _ _ tail head s t hdag hinj hne _ d D hd hmax hattains w hw
  obtain ⟨i₀, heq⟩ := hattains
  letI : Nonempty I := ⟨i₀⟩
  letI : NeZero (Fintype.card I) := ⟨Fintype.card_pos.ne'⟩
  let σ := (Fintype.equivFin I).symm
  let x := familyFractionalLoad (fun i => DirectedPath tail head s (t i))
    (fun _ p b => listUses p.arcs b) d w
  have hx : FractionalMultiflow tail head s t d x :=
    fractional_of_mixture tail head hd hw
  have hs : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hx.1, fun v => ?_⟩
    rw [hx.2]
    exact (σ.sum_comp (fun i => realEndpointBalance s (t i) (d i) v)).symm
  have hmax' : C1.largest (d ∘ σ) = D := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hmax (σ i))
    · obtain ⟨i, rfl⟩ := σ.surjective i₀
      rw [← heq]
      exact Finset.le_sup' (d ∘ σ) (Finset.mem_univ i)
  obtain ⟨r, hr⟩ := at_card h (Fintype.card I) V A tail head s (t ∘ σ) (d ∘ σ) x
    ((C1.ranked_iff_acyclic tail head).mp hdag) (hinj.comp σ.injective)
    (fun i => hne (σ i)) (fun i => hd (σ i))
    ((C1.equationOne_iff (hinj.comp σ.injective) (fun i => hne (σ i))).mpr hs)
  let P := fun i => DirectedPath tail head s (t i)
  let p : Routing tail head s t := Equiv.piCongrLeft P σ r
  have ep (i) : p (σ i) = r i := Equiv.piCongrLeft_apply_apply P σ r i
  refine ⟨p, fun a => ?_⟩
  have hp : routingLoad tail head d p a = routingLoad tail head (d ∘ σ) r a := by
    unfold routingLoad
    rw [← σ.sum_comp (fun j => d j * ((p j).flow a : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [ep]; rfl
  have bounds := hr a
  rw [hmax'] at bounds
  rw [familyIntegral_eq tail head, hp]
  change |routingLoad tail head (d ∘ σ) r a - x a| ≤ D
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem graphConjecture_implies_conjectureOne
    (h : GraphConjecture) : C1.ConjectureOne := by
  intro n V A _ _ _ _ tail head s t d x hac hinj hne hd heq
  have hdag := (C1.ranked_iff_acyclic tail head).mpr hac
  have hx := (C1.equationOne_iff hinj hne).mp heq
  obtain ⟨w, hw, hload⟩ := mixture_of_fractional tail head hdag hne hd hx
  have hpaths (i) : Nonempty (DirectedPath tail head s (t i)) := by
    obtain ⟨p, _⟩ := RealDecomposition.supported_path tail head hx
      (fun i => (hd i).le) i (hd i) (hne i)
    exact ⟨p⟩
  have hmax (i) : d i ≤ C1.largest d := Finset.le_sup' d (Finset.mem_univ i)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  obtain ⟨r, hr⟩ := h V A (Fin (n + 1)) tail head s t hdag hpaths d (C1.largest d)
    hd hmax ⟨i, hi.symm⟩ w hw
  refine ⟨r, fun a => ?_⟩
  have bounds := hr a
  rw [familyIntegral_eq tail head, hload] at bounds
  have hb := abs_le.mp bounds
  constructor <;> linarith

/-- B09, including the conversion to the project's aggregate equation (1). -/
theorem abstractConjecture_iff_conjectureOne :
    AbstractConjecture ↔ C1.ConjectureOne :=
  ⟨graphConjecture_implies_conjectureOne ∘ abstractConjecture_implies_graphConjecture,
   distinctGraphConjecture_implies_abstractConjecture ∘
     conjectureOne_implies_distinctGraphConjecture⟩

/-- Existence of a counterexample transfers in both directions. -/
theorem abstract_failure_iff_counterexample :
    (¬ AbstractConjecture) ↔ ∃ n : ℕ, C1.CounterexampleAt (n + 1) :=
  (not_congr abstractConjecture_iff_conjectureOne).trans C1.negation

/-! ### Pointwise counterexample transport -/

namespace TransitionDAG

/-- For a failing abstract mixture, the transition graph has an aggregate
flow with the same loads on all core arcs. Every routing fails there. -/
theorem transition_failure {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]
    (S : OrderedPathSystem E I) (d : I → ℝ) (D : ℝ)
    (w : ∀ i, S.Route i → ℝ) (hd : ∀ i, 0 < d i)
    (hfail : ¬ RouteFamilyRounding S.Route S.usesRoute d w D) :
    ∃ x, FractionalMultiflow (tail S) (head S) Vertex.source Vertex.terminal d x ∧
      (∀ e, x (coreArc S e) = familyFractionalLoad S.Route S.usesRoute d w e) ∧
      ∀ p : Routing (tail S) (head S) Vertex.source Vertex.terminal,
        ∃ e, D < |routingLoad (tail S) (head S) d p (coreArc S e) - x (coreArc S e)| := by
  let R := fun i => DirectedPath (tail S) (head S) Vertex.source (Vertex.terminal i)
  let b := fun i => (actualGeneratedEquiv S i).trans (S.routeEquiv i).symm
  have hb : ∀ i p e, S.usesRoute i (b i p) e = usesActualCore S i p e :=
    fun i p e => actualGeneratedEquiv_uses S i p e
  obtain ⟨u, hu, hload, hbad⟩ := transfer_failure R S.Route
    (usesActualCore S) S.usesRoute b hb d D w hfail
  refine ⟨_, fractional_of_mixture (tail S) (head S) hd hu, fun e => congrFun hload e, ?_⟩
  intro p
  by_contra! h
  apply hbad
  intro _
  refine ⟨p, fun e => ?_⟩
  have he := h e
  rw [← familyIntegral_eq (tail S) (head S) p] at he
  exact he

end TransitionDAG

/-- The ordered family extracted from a failed input also fails.
Its mixture realizes the given aggregate on every original arc. -/
theorem ordered_failure {n : ℕ} [NeZero n] {V A : Type}
    [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ)
    (hac : C1.Acyclic tail head) (hinj : Function.Injective t)
    (hne : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i)
    (hx : C1.EquationOne tail head s t d x) (hfail : C1.Fails tail head s t d x) :
    ∃ (S : OrderedPathSystem A (Fin n)) (u : ∀ i, S.Route i → ℝ),
      FamilyWeights S.Route u ∧ familyFractionalLoad S.Route S.usesRoute d u = x ∧
      ¬ RouteFamilyRounding S.Route S.usesRoute d u (C1.largest d) := by
  have hdag := (C1.ranked_iff_acyclic tail head).mpr hac
  have hf := (C1.equationOne_iff hinj hne).mp hx
  obtain ⟨w, hw, hload⟩ := mixture_of_fractional tail head hdag hne hd hf
  have hpaths (i) : Nonempty (DirectedPath tail head s (t i)) := by
    obtain ⟨p, _⟩ := RealDecomposition.supported_path tail head hf
      (fun i => (hd i).le) i (hd i) (hne i)
    exact ⟨p⟩
  let S := graphOrderedPathSystem tail head s t hdag hpaths
  let b := graphRouteEquiv tail head s t hdag hpaths
  let T := fun i => DirectedPath tail head s (t i)
  let useT := fun (_i : Fin n) (p : T _i) (a : A) => listUses p.arcs a
  have hb : ∀ i p a, useT i ((b i).symm p) a = S.usesRoute i p a := by
    intro i p a
    obtain ⟨q, rfl⟩ := (b i).surjective p
    rw [Equiv.symm_apply_apply]
    rfl
  have bad : ¬ RouteFamilyRounding T useT d w (C1.largest d) := by
    intro hg
    obtain ⟨p, hp⟩ := hg hw
    obtain ⟨a, ha⟩ := hfail p
    have he := hp a
    unfold T useT at he
    rw [familyIntegral_eq tail head, hload] at he
    rcases ha with h | h <;> linarith [abs_le.mp he]
  obtain ⟨u, hu, he, hbad⟩ := transfer_failure S.Route T S.usesRoute useT
    (fun i => (b i).symm) hb d (C1.largest d) w bad
  exact ⟨S, u, hu, he.trans (funext hload), hbad⟩

end Msverify.EstablishedBounds.Splice
