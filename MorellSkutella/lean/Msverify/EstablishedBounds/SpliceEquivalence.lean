/-
# SpliceEquivalence.lean — Stage 2 / B09 and B09a

Finite ordered path systems, exact splice closure, the transition-DAG
construction, and the no-extra-terminal-path theorem.  The latter is the
subtle direction of Theorem E: every path admitted by the constructed
start/transition/end graph is proved to be an original labelled path.
-/
import Msverify.Foundations.PrefixCrossing

namespace Msverify.EstablishedBounds.Splice

variable {E I : Type*} [Fintype E] [Fintype I]
variable [DecidableEq E]

/-- Proof-irrelevant list incidence used in route-family statements.  Its
definition fixes classical proposition decidability, avoiding accidental
dependence on which extensionally equal `DecidableEq` instance elaboration
selected. -/
noncomputable def listUses {α : Type*} (path : List α) (a : α) : Bool := by
  classical
  exact decide (a ∈ path)

/-- A finite ordered, commodity-labelled path system.  Paths are stored as
nonempty, repetition-free, strictly position-increasing lists. -/
structure OrderedPathSystem (E I : Type*)
    [Fintype E] [Fintype I] [DecidableEq E] where
  position : E → ℕ
  position_injective : Function.Injective position
  paths : I → Finset (List E)
  paths_nonempty : ∀ i, (paths i).Nonempty
  path_ne_nil : ∀ i p, p ∈ paths i → p ≠ []
  path_nodup : ∀ i p, p ∈ paths i → p.Nodup
  path_ordered : ∀ i p, p ∈ paths i →
    p.Pairwise (fun e f => position e < position f)
  splice_closed :
    ∀ i j (P Q preP postP preQ postQ : List E) (e : E),
      P ∈ paths i →
      Q ∈ paths j →
      P = preP ++ e :: postP →
      Q = preQ ++ e :: postQ →
      preP ++ e :: postQ ∈ paths j

namespace OrderedPathSystem

variable (S : OrderedPathSystem E I)

/-- Original labelled routes. -/
abbrev Route (i : I) := {p : List E // p ∈ S.paths i}

/-- A suffix is realizable by a path of commodity `j`. -/
def SuffixRealizable (j : I) (suffix : List E) : Prop :=
  ∃ Q ∈ S.paths j, ∃ pre, Q = pre ++ suffix

/-- Reverse description of a path in the constructed transition DAG.
The base witnesses a valid terminal exit; each `cons` witnesses one
admissible consecutive transition in some original path. -/
inductive BackGenerated (j : I) : List E → Prop
  | last (e : E) (Q pre : List E)
      (hQ : Q ∈ S.paths j)
      (heq : Q = pre ++ [e]) :
      BackGenerated j [e]
  | cons (e f : E) (rest : List E)
      (back : BackGenerated j (f :: rest))
      (i : I) (W pre post : List E)
      (hW : W ∈ S.paths i)
      (heq : W = pre ++ e :: f :: post) :
      BackGenerated j (e :: f :: rest)

/-- A projected source--terminal path in the constructed DAG: its first
element starts some original path, all transitions are generated above,
and the final element has a valid `j`-terminal exit. -/
def Generated (j : I) (path : List E) : Prop :=
  BackGenerated S j path ∧
  ∃ e rest, path = e :: rest ∧
    ∃ i W suffix, W ∈ S.paths i ∧ W = e :: suffix

/-- Every reverse-generated suffix occurs as a literal suffix of an
original path of the target commodity. -/
theorem suffixRealizable_of_backGenerated
    {j : I} {path : List E}
    (h : BackGenerated S j path) :
    S.SuffixRealizable j path := by
  induction h with
  | last e Q pre hQ heq =>
      exact ⟨Q, hQ, pre, heq⟩
  | cons e f rest back i W pre post hW hWeq ih =>
      obtain ⟨Q, hQ, preQ, hQeq⟩ := ih
      have hWsplit :
          W = (pre ++ [e]) ++ f :: post := by
        simpa [List.append_assoc] using hWeq
      have hsplice :=
        S.splice_closed i j W Q
          (pre ++ [e]) post preQ rest f
          hW hQ hWsplit hQeq
      refine ⟨(pre ++ [e]) ++ f :: rest, hsplice, pre, ?_⟩
      simp [List.append_assoc]

/-- If a nonempty suffix of an original path is selected, every one of
its consecutive transitions and its terminal exit is generated. -/
theorem backGenerated_of_suffix
    {j : I} {Q pre path : List E}
    (hQ : Q ∈ S.paths j)
    (hQeq : Q = pre ++ path)
    (hne : path ≠ []) :
    BackGenerated S j path := by
  induction path generalizing pre with
  | nil => exact (hne rfl).elim
  | cons e tail ih =>
      cases tail with
      | nil =>
          exact BackGenerated.last e Q pre hQ (by simpa using hQeq)
      | cons f rest =>
          have htailEq :
              Q = (pre ++ [e]) ++ f :: rest := by
            simpa [List.append_assoc] using hQeq
          exact BackGenerated.cons e f rest
            (ih htailEq (by simp))
            j Q pre rest hQ hQeq

/-- The core no-extra-path theorem.  Splice closure is used once for every
transition in reverse order and once more at the source. -/
theorem generated_iff_mem (j : I) (path : List E) :
    S.Generated j path ↔ path ∈ S.paths j := by
  constructor
  · rintro ⟨hback, e, rest, rfl, i, W, post, hW, hWeq⟩
    obtain ⟨Q, hQ, preQ, hQeq⟩ :=
      S.suffixRealizable_of_backGenerated hback
    have hsplice :=
      S.splice_closed i j W Q [] post preQ rest e
        hW hQ (by simpa using hWeq) hQeq
    simpa using hsplice
  · intro hmem
    have hne := S.path_ne_nil j path hmem
    obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    constructor
    · exact S.backGenerated_of_suffix
        (pre := []) hmem (by simp) (by simp)
    · exact ⟨e, rest, rfl, j, e :: rest, rest, hmem, rfl⟩

/-- Generated routes in the transition-DAG model. -/
abbrev GeneratedRoute (j : I) := {p : List E // S.Generated j p}

/-- Identity-on-lists equivalence between the original routes and every
source--terminal route in the constructed transition DAG. -/
def routeEquiv (j : I) : S.Route j ≃ S.GeneratedRoute j where
  toFun p := ⟨p.1, (S.generated_iff_mem j p.1).2 p.2⟩
  invFun p := ⟨p.1, (S.generated_iff_mem j p.1).1 p.2⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

noncomputable instance generatedRouteFintype (j : I) :
    Fintype (S.GeneratedRoute j) :=
  Fintype.ofEquiv (S.Route j) (S.routeEquiv j)

@[simp] theorem routeEquiv_val (j : I) (p : S.Route j) :
    (S.routeEquiv j p).1 = p.1 := rfl

/-- Incidence on an ordered path-system coordinate. -/
noncomputable def usesRoute (j : I) (p : S.Route j) (e : E) : Bool :=
  listUses p.1 e

/-- Incidence on a generated transition-DAG route. -/
noncomputable def usesGeneratedRoute
    (j : I) (p : S.GeneratedRoute j) (e : E) : Bool :=
  listUses p.1 e

@[simp] theorem routeEquiv_uses
    (j : I) (p : S.Route j) (e : E) :
    S.usesGeneratedRoute j (S.routeEquiv j p) e =
      S.usesRoute j p e := rfl

end OrderedPathSystem

/-- Probability weights for an arbitrary finite labelled route family. -/
def FamilyWeights
    (Route : I → Type*) [∀ i, Fintype (Route i)]
    (weight : ∀ i, Route i → ℝ) : Prop :=
  (∀ i p, 0 ≤ weight i p) ∧
  ∀ i, ∑ p, weight i p = 1

def familyFractionalLoad
    (Route : I → Type*) [∀ i, Fintype (Route i)]
    (uses : ∀ i, Route i → E → Bool)
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ) (e : E) : ℝ :=
  ∑ i, demand i *
    ∑ p, weight i p * if uses i p e then 1 else 0

def familyIntegralLoad
    (Route : I → Type*) [∀ i, Fintype (Route i)]
    (uses : ∀ i, Route i → E → Bool)
    (demand : I → ℝ) (choice : ∀ i, Route i) (e : E) : ℝ :=
  ∑ i, demand i * if uses i (choice i) e then 1 else 0

/-- One fixed route-family discrepancy assertion. -/
def RouteFamilyRounding
    (Route : I → Type*) [∀ i, Fintype (Route i)]
    (uses : ∀ i, Route i → E → Bool)
    (demand : I → ℝ) (weight : ∀ i, Route i → ℝ)
    (error : ℝ) : Prop :=
  FamilyWeights Route weight →
  ∃ choice : ∀ i, Route i,
    ∀ e,
      |familyIntegralLoad Route uses demand choice e -
        familyFractionalLoad Route uses demand weight e| ≤ error

omit [Fintype E] [DecidableEq E] in
/-- Transport one route-family rounding theorem across coordinate-preserving
equivalences of every labelled route set. -/
theorem routeFamilyRounding_at
    (R T : I → Type*) [∀ i, Fintype (R i)] [∀ i, Fintype (T i)]
    (usesR : ∀ i, R i → E → Bool)
    (usesT : ∀ i, T i → E → Bool)
    (equiv : ∀ i, R i ≃ T i)
    (huses : ∀ i p e, usesT i (equiv i p) e = usesR i p e)
    (demand : I → ℝ) (error : ℝ) (weightT : ∀ i, T i → ℝ)
    (hR : RouteFamilyRounding R usesR demand (fun i p => weightT i (equiv i p)) error) :
    RouteFamilyRounding T usesT demand weightT error := by
  unfold RouteFamilyRounding
  intro hweightT
  let weightR : ∀ i, R i → ℝ :=
    fun i p => weightT i (equiv i p)
  have hweightR : FamilyWeights R weightR := by
    constructor
    · intro i p
      exact hweightT.1 i (equiv i p)
    · intro i
      exact (equiv i).sum_comp (weightT i) |>.trans (hweightT.2 i)
  obtain ⟨choiceR, hchoiceR⟩ := hR hweightR
  let choiceT : ∀ i, T i := fun i => equiv i (choiceR i)
  refine ⟨choiceT, ?_⟩
  intro e
  have hintegral :
      familyIntegralLoad T usesT demand choiceT e =
        familyIntegralLoad R usesR demand choiceR e := by
    unfold familyIntegralLoad
    apply Finset.sum_congr rfl
    intro i _
    rw [huses]
  have hfractional :
      familyFractionalLoad T usesT demand weightT e =
        familyFractionalLoad R usesR demand weightR e := by
    unfold familyFractionalLoad
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun z : ℝ => demand i * z)
    symm
    calc
      (∑ p : R i,
        weightT i (equiv i p) *
          if usesR i p e then 1 else 0) =
        ∑ p : R i,
          weightT i (equiv i p) *
            if usesT i (equiv i p) e then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [huses]
      _ = ∑ p : T i,
          weightT i p * if usesT i p e then 1 else 0 :=
        (equiv i).sum_comp
          (fun p => weightT i p *
            if usesT i p e then 1 else 0)
  rw [hintegral, hfractional]
  exact hchoiceR e

omit [Fintype E] [DecidableEq E] in
theorem routeFamilyRounding_map
    (R T : I → Type*) [∀ i, Fintype (R i)] [∀ i, Fintype (T i)]
    (usesR : ∀ i, R i → E → Bool)
    (usesT : ∀ i, T i → E → Bool)
    (equiv : ∀ i, R i ≃ T i)
    (huses : ∀ i p e, usesT i (equiv i p) e = usesR i p e)
    (demand : I → ℝ) (error : ℝ)
    (hR : ∀ weightR, RouteFamilyRounding R usesR demand weightR error) :
    ∀ weightT, RouteFamilyRounding T usesT demand weightT error :=
  fun w => routeFamilyRounding_at R T usesR usesT equiv huses demand error w (hR _)

omit [Fintype E] [DecidableEq E] in
/-- A failed mixture transfers with its exact coordinate loads and label order. -/
theorem transfer_failure
    (R T : I → Type*) [∀ i, Fintype (R i)] [∀ i, Fintype (T i)]
    (usesR : ∀ i, R i → E → Bool)
    (usesT : ∀ i, T i → E → Bool)
    (equiv : ∀ i, R i ≃ T i)
    (huses : ∀ i p e, usesT i (equiv i p) e = usesR i p e)
    (demand : I → ℝ) (error : ℝ) (w : ∀ i, T i → ℝ)
    (hfail : ¬ RouteFamilyRounding T usesT demand w error) :
    ∃ u, FamilyWeights R u ∧
      familyFractionalLoad R usesR demand u = familyFractionalLoad T usesT demand w ∧
      ¬ RouteFamilyRounding R usesR demand u error := by
  let u := fun i p => w i (equiv i p)
  have bad : ¬ RouteFamilyRounding R usesR demand u error :=
    mt (routeFamilyRounding_at R T usesR usesT equiv huses demand error w) hfail
  refine ⟨u, ?_, ?_, bad⟩
  · by_contra hu
    exact bad (fun hw => (hu hw).elim)
  · funext e
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (fun z : ℝ => demand i * z)
    rw [← (equiv i).sum_comp (fun p => w i p * if usesT i p e then 1 else 0)]
    simp only [u, huses]

omit [Fintype E] [DecidableEq E] in
/-- Route-family discrepancy is invariant under those equivalences. -/
theorem routeFamilyRounding_equiv
    (R T : I → Type*) [∀ i, Fintype (R i)] [∀ i, Fintype (T i)]
    (usesR : ∀ i, R i → E → Bool)
    (usesT : ∀ i, T i → E → Bool)
    (equiv : ∀ i, R i ≃ T i)
    (huses : ∀ i p e, usesT i (equiv i p) e = usesR i p e)
    (demand : I → ℝ) (error : ℝ) :
    (∀ weightR,
      RouteFamilyRounding R usesR demand weightR error) ↔
    (∀ weightT,
      RouteFamilyRounding T usesT demand weightT error) := by
  constructor
  · exact routeFamilyRounding_map R T usesR usesT equiv huses
      demand error
  · let inverse : ∀ i, T i ≃ R i := fun i => (equiv i).symm
    have hinverse :
        ∀ i p e, usesR i (inverse i p) e = usesT i p e := by
      intro i p e
      have h := huses i ((equiv i).symm p) e
      simpa [inverse] using h.symm
    exact routeFamilyRounding_map T R usesT usesR inverse hinverse
      demand error

/-- B09, reverse construction in exact route-family form. -/
theorem original_iff_transitionDAGRounding
    (S : OrderedPathSystem E I)
    (demand : I → ℝ) (error : ℝ) :
    (∀ weight,
      RouteFamilyRounding S.Route S.usesRoute demand weight error) ↔
    (∀ weight,
      RouteFamilyRounding S.GeneratedRoute S.usesGeneratedRoute
        demand weight error) := by
  exact routeFamilyRounding_equiv
    S.Route S.GeneratedRoute S.usesRoute S.usesGeneratedRoute
    S.routeEquiv (fun i p e => (S.routeEquiv_uses i p e).symm)
    demand error

section ActualDAG

variable {V A : Type*}
variable (tail head : A → V)

/-- Walk predicate for the actual-DAG direction. -/
def ArcWalk (start finish : V) : List A → Prop
  | [] => start = finish
  | a :: rest => tail a = start ∧ ArcWalk (head a) finish rest

theorem arcWalk_append
    {start middle finish : V} {left right : List A}
    (hleft : ArcWalk tail head start middle left)
    (hright : ArcWalk tail head middle finish right) :
    ArcWalk tail head start finish (left ++ right) := by
  induction left generalizing start with
  | nil =>
      simpa [ArcWalk] using hleft ▸ hright
  | cons a rest ih =>
      have htail : tail a = start := hleft.1
      have hrest := hleft.2
      simp only [List.cons_append, ArcWalk]
      exact ⟨htail, ih hrest⟩

theorem arcWalk_split
    {start finish : V} (left right : List A)
    (hwalk : ArcWalk tail head start finish (left ++ right)) :
    ∃ middle,
      ArcWalk tail head start middle left ∧
      ArcWalk tail head middle finish right := by
  induction left generalizing start with
  | nil =>
      exact ⟨start, by simp [ArcWalk], by simpa [ArcWalk] using hwalk⟩
  | cons a rest ih =>
      have htail : tail a = start := hwalk.1
      have hrest :
          ArcWalk tail head (head a) finish (rest ++ right) := hwalk.2
      obtain ⟨middle, hleft, hright⟩ := ih hrest
      exact ⟨middle, ⟨htail, hleft⟩, hright⟩

theorem arcWalk_end
    {start finish : V} {arcs : List A}
    (hne : arcs ≠ [])
    (hwalk : ArcWalk tail head start finish arcs) :
    head (arcs.getLast hne) = finish := by
  induction arcs generalizing start with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
      cases rest with
      | nil => simpa [ArcWalk] using hwalk.2
      | cons b rest =>
          exact ih (by simp) hwalk.2

theorem arcWalk_chain
    {start finish : V} {arcs : List A}
    (hwalk : ArcWalk tail head start finish arcs) :
    arcs.IsChain (fun a b => head a = tail b) := by
  induction arcs generalizing start with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
      cases rest with
      | nil => exact List.IsChain.singleton a
      | cons b rest =>
          exact List.IsChain.cons_cons hwalk.2.1.symm (ih hwalk.2)

theorem arcWalk_rank_chain
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    {start finish : V} {arcs : List A}
    (hwalk : ArcWalk tail head start finish arcs) :
    (start :: arcs.map head).IsChain (fun u v => rank u < rank v) := by
  induction arcs generalizing start with
  | nil => exact List.IsChain.singleton start
  | cons a rest ih =>
      apply List.IsChain.cons_cons
      · rw [← hwalk.1]
        exact hrank a
      · exact ih hwalk.2

theorem directedPath_to_arcWalk
    {start finish : V}
    (p : DirectedPath tail head start finish) :
    ArcWalk tail head start finish p.arcs := by
  have aux :
      ∀ (arcs : List A) (hne : arcs ≠ []) (u v : V),
        tail (arcs.head hne) = u →
        head (arcs.getLast hne) = v →
        arcs.IsChain (fun a b => head a = tail b) →
        ArcWalk tail head u v arcs := by
    intro arcs
    induction arcs using List.twoStepInduction with
    | nil =>
        intro hne
        exact (hne rfl).elim
    | singleton a =>
        intro _ u v hstart hend _
        exact ⟨by simpa using hstart, by simpa [ArcWalk] using hend⟩
    | cons_cons a b rest _ ih =>
        intro _ u v hstart hend hchain
        refine ⟨by simpa using hstart, ?_⟩
        rw [hchain.rel]
        exact ih b (by simp) (tail b) v rfl
          (by simpa using hend) hchain.tail
  exact aux p.arcs p.arcs_ne_nil start finish
    p.start_eq p.end_eq p.chain

/-- A nonempty ranked walk is a genuine simple directed path. -/
def directedPathOfArcWalk
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    {start finish : V} (arcs : List A)
    (hne : arcs ≠ [])
    (hwalk : ArcWalk tail head start finish arcs) :
    DirectedPath tail head start finish where
  arcs := arcs
  arcs_ne_nil := hne
  arc_nodup := by
    apply List.Nodup.of_map head
    exact (arcWalk_rank_chain tail head rank hrank hwalk).pairwise.nodup.tail
  start_eq := by
    cases arcs with
    | nil => exact (hne rfl).elim
    | cons a rest => exact hwalk.1
  end_eq := arcWalk_end tail head hne hwalk
  chain := arcWalk_chain tail head hwalk
  vertex_nodup :=
    (arcWalk_rank_chain tail head rank hrank hwalk).pairwise.nodup

@[simp] theorem directedPathOfArcWalk_arcs
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    {start finish : V} (arcs : List A)
    (hne : arcs ≠ [])
    (hwalk : ArcWalk tail head start finish arcs) :
    (directedPathOfArcWalk tail head rank hrank arcs hne hwalk).arcs =
      arcs := rfl

/-- Splice two actual DAG paths at a common arc. -/
noncomputable def spliceDirectedPath
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    {s ti tj : V}
    (P : DirectedPath tail head s ti)
    (Q : DirectedPath tail head s tj)
    (preP postP preQ postQ : List A) (e : A)
    (hP : P.arcs = preP ++ e :: postP)
    (hQ : Q.arcs = preQ ++ e :: postQ) :
    DirectedPath tail head s tj := by
  let preList := preP ++ [e]
  have hpwalk := directedPath_to_arcWalk tail head P
  have hqwalk := directedPath_to_arcWalk tail head Q
  have hpfull :
      ArcWalk tail head s ti (preList ++ postP) := by
    simpa [preList, List.append_assoc] using hP ▸ hpwalk
  have hqfull :
      ArcWalk tail head s tj ((preQ ++ [e]) ++ postQ) := by
    simpa [List.append_assoc] using hQ ▸ hqwalk
  have hpref :
      ArcWalk tail head s (head e) preList := by
    obtain ⟨mid, hpre, _⟩ :=
      arcWalk_split tail head preList postP hpfull
    have hend :=
      arcWalk_end tail head (arcs := preList)
        (by simp [preList]) hpre
    have hmid : mid = head e := by
      simpa [preList] using hend.symm
    simpa [hmid] using hpre
  have hqpost :
      ArcWalk tail head (head e) tj postQ := by
    obtain ⟨mid, hpre, hpost⟩ :=
      arcWalk_split tail head (preQ ++ [e]) postQ hqfull
    have hend :=
      arcWalk_end tail head (arcs := preQ ++ [e])
        (by simp) hpre
    have hmid : mid = head e := by
      simpa using hend.symm
    simpa [hmid] using hpost
  exact directedPathOfArcWalk tail head rank hrank
    (preList ++ postQ) (by simp [preList])
    (arcWalk_append tail head hpref hqpost)

@[simp] theorem spliceDirectedPath_arcs
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    {s ti tj : V}
    (P : DirectedPath tail head s ti)
    (Q : DirectedPath tail head s tj)
    (preP postP preQ postQ : List A) (e : A)
    (hP : P.arcs = preP ++ e :: postP)
    (hQ : Q.arcs = preQ ++ e :: postQ) :
    (spliceDirectedPath tail head rank hrank P Q
      preP postP preQ postQ e hP hQ).arcs =
        preP ++ e :: postQ := by
  unfold spliceDirectedPath
  simp [List.append_assoc]

variable [Fintype A] [DecidableEq V] [DecidableEq A]

/-- The ordered path system canonically extracted from an actual ranked
DAG. -/
noncomputable def graphOrderedPathSystem
    (s : V) (terminal : I → V)
    (hdag : IsRankedDAG tail head)
    (hroutes : ∀ i, Nonempty (DirectedPath tail head s (terminal i))) :
    OrderedPathSystem A I := by
  classical
  let rank : V → ℕ := Classical.choose hdag
  have hrank : ∀ a, rank (tail a) < rank (head a) :=
    Classical.choose_spec hdag
  let position : A → ℕ :=
    topologicalArcPosition (tail := tail) rank
  let paths : I → Finset (List A) :=
    fun i => Finset.univ.image
      (fun p : DirectedPath tail head s (terminal i) => p.arcs)
  refine
    { position := position
      position_injective :=
        topologicalArcPosition_injective tail rank
      paths := paths
      paths_nonempty := ?_
      path_ne_nil := ?_
      path_nodup := ?_
      path_ordered := ?_
      splice_closed := ?_ }
  · intro i
    let p := Classical.choice (hroutes i)
    exact ⟨p.arcs, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  · intro i p hp
    obtain ⟨route, _, rfl⟩ := Finset.mem_image.mp hp
    exact route.arcs_ne_nil
  · intro i p hp
    obtain ⟨route, _, rfl⟩ := Finset.mem_image.mp hp
    exact route.arc_nodup
  · intro i p hp
    obtain ⟨route, _, rfl⟩ := Finset.mem_image.mp hp
    exact DirectedPath.positions_pairwise
      (tail := tail) (head := head) route
      (topologicalArcPosition_isTopological tail head rank hrank)
  · intro i j P Q preP postP preQ postQ e hPin hQin hP hQ
    obtain ⟨p, _, hpArcs⟩ := Finset.mem_image.mp hPin
    obtain ⟨q, _, hqArcs⟩ := Finset.mem_image.mp hQin
    have hpSplit : p.arcs = preP ++ e :: postP := hpArcs.trans hP
    have hqSplit : q.arcs = preQ ++ e :: postQ := hqArcs.trans hQ
    let r := spliceDirectedPath tail head rank hrank p q
      preP postP preQ postQ e hpSplit hqSplit
    exact Finset.mem_image.mpr
      ⟨r, Finset.mem_univ _, by
        exact spliceDirectedPath_arcs tail head rank hrank p q
          preP postP preQ postQ e hpSplit hqSplit⟩

/-- Actual DAG routes are in bijection with the routes of the extracted
ordered system, preserving every arc coordinate. -/
noncomputable def graphRouteEquiv
    (s : V) (terminal : I → V)
    (hdag : IsRankedDAG tail head)
    (hroutes : ∀ i, Nonempty (DirectedPath tail head s (terminal i)))
    (i : I) :
    DirectedPath tail head s (terminal i) ≃
      (graphOrderedPathSystem tail head s terminal hdag hroutes).Route i := by
  classical
  let S := graphOrderedPathSystem tail head s terminal hdag hroutes
  let f : DirectedPath tail head s (terminal i) → S.Route i :=
    fun p => ⟨p.arcs,
      Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    apply DirectedPath.ext
    exact congrArg Subtype.val hpq
  · intro q
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp q.2
    refine ⟨p, ?_⟩
    apply Subtype.ext
    exact hp

/-- B09, actual-DAG-to-ordered-system direction at the exact route-mixture
level. -/
theorem graph_iff_orderedSystemRounding
    (s : V) (terminal : I → V)
    (hdag : IsRankedDAG tail head)
    (hroutes : ∀ i, Nonempty (DirectedPath tail head s (terminal i)))
    (demand : I → ℝ) (error : ℝ) :
    let S := graphOrderedPathSystem tail head s terminal hdag hroutes
    (∀ weight,
      RouteFamilyRounding
        (fun i => DirectedPath tail head s (terminal i))
        (fun _ p a => listUses p.arcs a)
        demand weight error) ↔
    (∀ weight,
      RouteFamilyRounding S.Route S.usesRoute demand weight error) := by
  dsimp
  apply routeFamilyRounding_equiv
    (fun i => DirectedPath tail head s (terminal i))
    (graphOrderedPathSystem tail head s terminal hdag hroutes).Route
    (fun _ p a => listUses p.arcs a)
    (graphOrderedPathSystem tail head s terminal hdag hroutes).usesRoute
    (graphRouteEquiv tail head s terminal hdag hroutes)
  intro i p a
  rfl

end ActualDAG

/-- B09a: the abstract conjecture, isolated as an open proposition rather
than asserted. -/
def AbstractConjecture : Prop :=
  ∀ (E I : Type) [Fintype E] [Fintype I] [DecidableEq E]
    (S : OrderedPathSystem E I)
    (demand : I → ℝ) (dmax : ℝ),
    (∀ i, 0 < demand i) →
    (∀ i, demand i ≤ dmax) →
    (∃ i, demand i = dmax) →
    ∀ weight,
      RouteFamilyRounding S.Route S.usesRoute demand weight dmax

end Msverify.EstablishedBounds.Splice
