/-
# PrefixCrossing.lean — Stage 1 / F10

The exact PRE inequalities use an injective total arc position that
increases along every directed path.  They are first proved pathwise, then
summed through the explicit F02 path-decomposition witness.  A second,
independent theorem proves the rank-block specialization directly from
conservation on two vertex regions.
-/
import Msverify.Foundations.FlowBasics

namespace Msverify

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

/-- Arcs of `E` whose tails have topological rank at most `τ`. -/
def arcPrefixLE (rank : V → ℕ) (τ : ℕ) (E : Finset A) : Finset A :=
  E.filter fun a => rank (tail a) ≤ τ

/-- Arcs of `E` whose tails have topological rank strictly below `τ`. -/
def arcPrefixLT (rank : V → ℕ) (τ : ℕ) (E : Finset A) : Finset A :=
  E.filter fun a => rank (tail a) < τ

/-- Total real flow mass on a finite arc set. -/
def arcMass (flow : A → ℝ) (E : Finset A) : ℝ :=
  ∑ a ∈ E, flow a

/-- Rank-prefix vertices lying inside `S`. -/
def insideVertexPrefix
    (rank : V → ℕ) (τ : ℕ) (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∈ S ∧ rank v ≤ τ

/-- Rank-prefix vertices lying outside `S`. -/
def outsideVertexPrefix
    (rank : V → ℕ) (τ : ℕ) (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => v ∉ S ∧ rank v ≤ τ

/-- Weak prefix for an arbitrary numeric arc position. -/
def orderedArcPrefixLE
    (position : A → ℕ) (τ : ℕ) (E : Finset A) : Finset A :=
  E.filter fun a => position a ≤ τ

/-- Strict prefix for an arbitrary numeric arc position. -/
def orderedArcPrefixLT
    (position : A → ℕ) (τ : ℕ) (E : Finset A) : Finset A :=
  E.filter fun a => position a < τ

/-- Path-list entry count in a weak arc-position prefix. -/
def orderedListInLE
    (arcs : List A) (position : A → ℕ) (τ : ℕ) (S : Finset V) : ℕ :=
  (arcs.filter fun a =>
    tail a ∉ S ∧ head a ∈ S ∧ position a ≤ τ).length

/-- Path-list entry count in a strict arc-position prefix. -/
def orderedListInLT
    (arcs : List A) (position : A → ℕ) (τ : ℕ) (S : Finset V) : ℕ :=
  (arcs.filter fun a =>
    tail a ∉ S ∧ head a ∈ S ∧ position a < τ).length

/-- Path-list exit count in a weak arc-position prefix. -/
def orderedListOutLE
    (arcs : List A) (position : A → ℕ) (τ : ℕ) (S : Finset V) : ℕ :=
  (arcs.filter fun a =>
    tail a ∈ S ∧ head a ∉ S ∧ position a ≤ τ).length

/-- Path-list exit count in a strict arc-position prefix. -/
def orderedListOutLT
    (arcs : List A) (position : A → ℕ) (τ : ℕ) (S : Finset V) : ℕ :=
  (arcs.filter fun a =>
    tail a ∈ S ∧ head a ∉ S ∧ position a < τ).length

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListInLE_nil
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListInLE tail head [] position τ S = 0 := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListInLE_cons
    (first : A) (rest : List A)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListInLE tail head (first :: rest) position τ S =
      if tail first ∉ S ∧ head first ∈ S ∧ position first ≤ τ
      then orderedListInLE tail head rest position τ S + 1
      else orderedListInLE tail head rest position τ S := by
  by_cases h :
      tail first ∉ S ∧ head first ∈ S ∧ position first ≤ τ <;>
    simp [orderedListInLE, h]

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListInLT_nil
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListInLT tail head [] position τ S = 0 := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListInLT_cons
    (first : A) (rest : List A)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListInLT tail head (first :: rest) position τ S =
      if tail first ∉ S ∧ head first ∈ S ∧ position first < τ
      then orderedListInLT tail head rest position τ S + 1
      else orderedListInLT tail head rest position τ S := by
  by_cases h :
      tail first ∉ S ∧ head first ∈ S ∧ position first < τ <;>
    simp [orderedListInLT, h]

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListOutLE_nil
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListOutLE tail head [] position τ S = 0 := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListOutLE_cons
    (first : A) (rest : List A)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListOutLE tail head (first :: rest) position τ S =
      if tail first ∈ S ∧ head first ∉ S ∧ position first ≤ τ
      then orderedListOutLE tail head rest position τ S + 1
      else orderedListOutLE tail head rest position τ S := by
  by_cases h :
      tail first ∈ S ∧ head first ∉ S ∧ position first ≤ τ <;>
    simp [orderedListOutLE, h]

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListOutLT_nil
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListOutLT tail head [] position τ S = 0 := rfl

omit [Fintype V] [Fintype A] in
@[simp] theorem orderedListOutLT_cons
    (first : A) (rest : List A)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    orderedListOutLT tail head (first :: rest) position τ S =
      if tail first ∈ S ∧ head first ∉ S ∧ position first < τ
      then orderedListOutLT tail head rest position τ S + 1
      else orderedListOutLT tail head rest position τ S := by
  by_cases h :
      tail first ∈ S ∧ head first ∉ S ∧ position first < τ <;>
    simp [orderedListOutLT, h]

omit [Fintype V] in
theorem DirectedPath.ordered_inLE_mass
    {s t : V} (p : DirectedPath tail head s t)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    arcMass (fun a => (p.flow a : ℝ))
        (orderedArcPrefixLE position τ (inCut tail head S)) =
      orderedListInLE tail head p.arcs position τ S := by
  classical
  unfold arcMass orderedArcPrefixLE orderedListInLE inCut
  simp_rw [DirectedPath.flow,
    arcListFlow_eq_indicator p.arc_nodup]
  simp
  rw [← List.toFinset_card_of_nodup (p.arc_nodup.filter _)]
  congr 1
  ext a
  simp [and_assoc, and_left_comm, and_comm]

omit [Fintype V] in
theorem DirectedPath.ordered_inLT_mass
    {s t : V} (p : DirectedPath tail head s t)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    arcMass (fun a => (p.flow a : ℝ))
        (orderedArcPrefixLT position τ (inCut tail head S)) =
      orderedListInLT tail head p.arcs position τ S := by
  classical
  unfold arcMass orderedArcPrefixLT orderedListInLT inCut
  simp_rw [DirectedPath.flow,
    arcListFlow_eq_indicator p.arc_nodup]
  simp
  rw [← List.toFinset_card_of_nodup (p.arc_nodup.filter _)]
  congr 1
  ext a
  simp [and_assoc, and_left_comm, and_comm]

omit [Fintype V] in
theorem DirectedPath.ordered_outLE_mass
    {s t : V} (p : DirectedPath tail head s t)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    arcMass (fun a => (p.flow a : ℝ))
        (orderedArcPrefixLE position τ (outCut tail head S)) =
      orderedListOutLE tail head p.arcs position τ S := by
  classical
  unfold arcMass orderedArcPrefixLE orderedListOutLE outCut
  simp_rw [DirectedPath.flow,
    arcListFlow_eq_indicator p.arc_nodup]
  simp
  rw [← List.toFinset_card_of_nodup (p.arc_nodup.filter _)]
  congr 1
  ext a
  simp [and_assoc, and_left_comm, and_comm]

omit [Fintype V] in
theorem DirectedPath.ordered_outLT_mass
    {s t : V} (p : DirectedPath tail head s t)
    (position : A → ℕ) (τ : ℕ) (S : Finset V) :
    arcMass (fun a => (p.flow a : ℝ))
        (orderedArcPrefixLT position τ (outCut tail head S)) =
      orderedListOutLT tail head p.arcs position τ S := by
  classical
  unfold arcMass orderedArcPrefixLT orderedListOutLT outCut
  simp_rw [DirectedPath.flow,
    arcListFlow_eq_indicator p.arc_nodup]
  simp
  rw [← List.toFinset_card_of_nodup (p.arc_nodup.filter _)]
  congr 1
  ext a
  simp [and_assoc, and_left_comm, and_comm]

omit [Fintype V] [Fintype A] in
theorem ordered_list_counts_zero_of_after
    (arcs : List A) (position : A → ℕ) (τ : ℕ) (S : Finset V)
    (hafter : ∀ a ∈ arcs, τ < position a) :
    orderedListInLE tail head arcs position τ S = 0 ∧
      orderedListInLT tail head arcs position τ S = 0 ∧
      orderedListOutLE tail head arcs position τ S = 0 ∧
      orderedListOutLT tail head arcs position τ S = 0 := by
  have hinLE :
      (arcs.filter fun a =>
        tail a ∉ S ∧ head a ∈ S ∧ position a ≤ τ) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [not_le.mpr (hafter a ha)]
  have hinLT :
      (arcs.filter fun a =>
        tail a ∉ S ∧ head a ∈ S ∧ position a < τ) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hgt := hafter a ha
    have hnot : ¬ position a < τ := by omega
    simp [hnot]
  have houtLE :
      (arcs.filter fun a =>
        tail a ∈ S ∧ head a ∉ S ∧ position a ≤ τ) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    simp [not_le.mpr (hafter a ha)]
  have houtLT :
      (arcs.filter fun a =>
        tail a ∈ S ∧ head a ∉ S ∧ position a < τ) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hgt := hafter a ha
    have hnot : ¬ position a < τ := by omega
    simp [hnot]
  unfold orderedListInLE orderedListInLT
    orderedListOutLE orderedListOutLT
  rw [hinLE, hinLT, houtLE, houtLT]
  simp

omit [Fintype V] [Fintype A] in
/-- Pathwise PRE for an arbitrary arc position that strictly increases
along this path. -/
theorem ordered_arc_list_crossing
    (position : A → ℕ) (τ : ℕ) (S : Finset V)
    (u : V) (arcs : List A)
    (hstart : ∀ hne : arcs ≠ [], tail (arcs.head hne) = u)
    (hchain : arcs.IsChain fun a b => head a = tail b)
    (hposition : arcs.Pairwise fun a b => position a < position b) :
    (u ∉ S →
      orderedListInLE tail head arcs position τ S ≤
          1 + orderedListOutLT tail head arcs position τ S ∧
      orderedListOutLE tail head arcs position τ S ≤
          orderedListInLT tail head arcs position τ S) ∧
    (u ∈ S →
      orderedListInLE tail head arcs position τ S ≤
          orderedListOutLT tail head arcs position τ S ∧
      orderedListOutLE tail head arcs position τ S ≤
          1 + orderedListInLT tail head arcs position τ S) := by
  revert u
  induction arcs using List.twoStepInduction with
  | nil =>
      intro u _
      simp
  | singleton first =>
      intro u hstart
      have htail : tail first = u := hstart (by simp)
      by_cases hu : u ∈ S
      · by_cases hhead : head first ∈ S
        · simp [htail, hu, hhead]
        · by_cases hle : position first ≤ τ <;>
            by_cases hlt : position first < τ <;>
            simp [htail, hu, hhead, hle, hlt]
      · by_cases hhead : head first ∈ S
        · by_cases hle : position first ≤ τ <;>
            by_cases hlt : position first < τ <;>
            simp [htail, hu, hhead, hle, hlt]
        · simp [htail, hu, hhead]
  | cons_cons first second rest _ ih =>
      intro u hstart
      have htail : tail first = u := hstart (by simp)
      have hnext : tail second = head first := hchain.rel.symm
      have hstartRest :
          ∀ hne : second :: rest ≠ [],
            tail ((second :: rest).head hne) = head first := by
        intro _
        simpa using hnext
      have ihRest :=
        ih second hchain.tail hposition.tail
          (head first) hstartRest
      have hfirstBefore :
          ∀ a ∈ second :: rest, position first < position a :=
        (List.pairwise_cons.mp hposition).1
      by_cases hbefore : position first < τ
      · by_cases hu : u ∈ S
        · by_cases hhead : head first ∈ S
          · have hrec := ihRest.2 hhead
            simp [htail, hu, hhead, hbefore, hbefore.le] at hrec ⊢
            omega
          · have hrec := ihRest.1 hhead
            simp [htail, hu, hhead, hbefore, hbefore.le] at hrec ⊢
            omega
        · by_cases hhead : head first ∈ S
          · have hrec := ihRest.2 hhead
            simp [htail, hu, hhead, hbefore, hbefore.le] at hrec ⊢
            omega
          · have hrec := ihRest.1 hhead
            simp [htail, hu, hhead, hbefore, hbefore.le] at hrec ⊢
            omega
      · have htailAfter :
            ∀ a ∈ second :: rest, τ < position a := by
          intro a ha
          have hstrict := hfirstBefore a ha
          omega
        obtain ⟨hinLE, hinLT, houtLE, houtLT⟩ :=
          ordered_list_counts_zero_of_after
            (tail := tail) (head := head)
            (second :: rest) position τ S htailAfter
        by_cases hu : u ∈ S <;>
          by_cases hhead : head first ∈ S <;>
          by_cases hle : position first ≤ τ <;>
          simp [htail, hu, hhead, hbefore, hle,
            hinLE, hinLT, houtLE, houtLT]

/-- An arc position is topological when consecutive arcs of every directed
walk receive strictly increasing positions. -/
def IsTopologicalArcPosition (position : A → ℕ) : Prop :=
  ∀ a b, head a = tail b → position a < position b

omit [Fintype V] [Fintype A] in
theorem DirectedPath.positions_pairwise
    {s t : V} (p : DirectedPath tail head s t)
    {position : A → ℕ}
    (hposition : IsTopologicalArcPosition tail head position) :
    p.arcs.Pairwise fun a b => position a < position b := by
  apply List.IsChain.pairwise
  apply p.chain.imp
  intro a b hab
  exact hposition a b hab

/-- A concrete total arc position: a topological tail-rank block followed
by an injective finite tie-break inside the block. -/
noncomputable def topologicalArcPosition
    (rank : V → ℕ) (a : A) : ℕ :=
  rank (tail a) * (Fintype.card A + 1) +
    ((Fintype.equivFin A) a : ℕ)

omit [Fintype V] in
theorem topologicalArcPosition_injective
    (rank : V → ℕ) :
    Function.Injective
      (topologicalArcPosition (tail := tail) rank : A → ℕ) := by
  intro a b hab
  let block := Fintype.card A + 1
  have hblock : 0 < block := by
    simp [block]
  have hindexA :
      ((Fintype.equivFin A) a : ℕ) < block :=
    (Fintype.equivFin A a).isLt.trans (Nat.lt_succ_self _)
  have hindexB :
      ((Fintype.equivFin A) b : ℕ) < block :=
    (Fintype.equivFin A b).isLt.trans (Nat.lt_succ_self _)
  have hmod := congrArg (fun n => n % block) hab
  have hindex :
      ((Fintype.equivFin A) a : ℕ) =
        ((Fintype.equivFin A) b : ℕ) := by
    simpa [topologicalArcPosition, block,
      Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hindexA,
      Nat.mod_eq_of_lt hindexB] using hmod
  apply (Fintype.equivFin A).injective
  exact Fin.ext hindex

omit [Fintype V] in
theorem topologicalArcPosition_isTopological
    (rank : V → ℕ)
    (hrank : ∀ a, rank (tail a) < rank (head a)) :
    IsTopologicalArcPosition tail head
      (topologicalArcPosition (tail := tail) rank) := by
  intro a b hab
  let block := Fintype.card A + 1
  have hindex :
      ((Fintype.equivFin A) a : ℕ) < block :=
    (Fintype.equivFin A a).isLt.trans (Nat.lt_succ_self _)
  have hrankAB : rank (tail a) < rank (tail b) := by
    rw [← hab]
    exact hrank a
  calc
    topologicalArcPosition (tail := tail) rank a
        < rank (tail a) * block + block := by
          unfold topologicalArcPosition
          exact Nat.add_lt_add_left hindex _
    _ = (rank (tail a) + 1) * block := by
          rw [Nat.add_mul]
          simp
    _ ≤ rank (tail b) * block :=
      Nat.mul_le_mul_right block (Nat.succ_le_of_lt hrankAB)
    _ ≤ topologicalArcPosition (tail := tail) rank b := by
          unfold topologicalArcPosition
          exact Nat.le_add_right _ _

omit [Fintype V] in
/-- Pathwise PRE in the exact total-order model. -/
theorem DirectedPath.ordered_crossing_inequalities
    {s t : V} (p : DirectedPath tail head s t)
    (position : A → ℕ)
    (hposition : IsTopologicalArcPosition tail head position)
    (S : Finset V) (τ : ℕ) :
    (s ∉ S →
      arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLE position τ (inCut tail head S)) ≤
        1 + arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLT position τ (outCut tail head S)) ∧
      arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLE position τ (outCut tail head S)) ≤
        arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLT position τ (inCut tail head S))) ∧
    (s ∈ S →
      arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLE position τ (inCut tail head S)) ≤
        arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLT position τ (outCut tail head S)) ∧
      arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLE position τ (outCut tail head S)) ≤
        1 + arcMass (fun a => (p.flow a : ℝ))
          (orderedArcPrefixLT position τ (inCut tail head S))) := by
  have hlist := ordered_arc_list_crossing
    (tail := tail) (head := head) position τ S s p.arcs
    (fun _ => p.start_eq) p.chain
    (DirectedPath.positions_pairwise
      (tail := tail) (head := head) p hposition)
  rw [p.ordered_inLE_mass, p.ordered_inLT_mass,
    p.ordered_outLE_mass, p.ordered_outLT_mass]
  exact_mod_cast hlist

/-- Exact PRE for every threshold of an arbitrary topological total arc
position. F02 remains visible as the decomposition hypothesis. -/
theorem ordered_prefix_crossing_inequalities
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    (position : A → ℕ)
    (hposition : IsTopologicalArcPosition tail head position)
    (S : Finset V) (τ : ℕ) :
    (s ∉ S →
      arcMass flow
          (orderedArcPrefixLE position τ (inCut tail head S)) ≤
        value + arcMass flow
          (orderedArcPrefixLT position τ (outCut tail head S)) ∧
      arcMass flow
          (orderedArcPrefixLE position τ (outCut tail head S)) ≤
        arcMass flow
          (orderedArcPrefixLT position τ (inCut tail head S))) ∧
    (s ∈ S →
      arcMass flow
          (orderedArcPrefixLE position τ (inCut tail head S)) ≤
        arcMass flow
          (orderedArcPrefixLT position τ (outCut tail head S)) ∧
      arcMass flow
          (orderedArcPrefixLE position τ (outCut tail head S)) ≤
        value + arcMass flow
          (orderedArcPrefixLT position τ (inCut tail head S))) := by
  obtain ⟨weight, hweight, hsum, hreconstruct⟩ := hdec
  have hmass (E : Finset A) :
      arcMass flow E =
        ∑ p, weight p *
          arcMass (fun a => (p.flow a : ℝ)) E := by
    unfold arcMass
    calc
      (∑ a ∈ E, flow a) =
          ∑ a ∈ E, ∑ p, weight p * (p.flow a : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        exact hreconstruct a
      _ = ∑ p, ∑ a ∈ E, weight p * (p.flow a : ℝ) := by
        rw [Finset.sum_comm]
      _ = ∑ p, weight p * ∑ a ∈ E, (p.flow a : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
  have hpath (p : DirectedPath tail head s t) :=
    DirectedPath.ordered_crossing_inequalities
      (tail := tail) (head := head)
      p position hposition S τ
  constructor
  · intro hs
    constructor
    · calc
        arcMass flow
            (orderedArcPrefixLE position τ (inCut tail head S)) =
            ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLE position τ
                  (inCut tail head S)) :=
          hmass _
        _ ≤ ∑ p, weight p *
              (1 + arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLT position τ
                  (outCut tail head S))) := by
          apply Finset.sum_le_sum
          intro p _
          exact mul_le_mul_of_nonneg_left ((hpath p).1 hs).1 (hweight p)
        _ = value + arcMass flow
              (orderedArcPrefixLT position τ
                (outCut tail head S)) := by
          simp_rw [mul_add, mul_one]
          rw [Finset.sum_add_distrib, hsum, hmass]
    · calc
        arcMass flow
            (orderedArcPrefixLE position τ (outCut tail head S)) =
            ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLE position τ
                  (outCut tail head S)) :=
          hmass _
        _ ≤ ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLT position τ
                  (inCut tail head S)) := by
          apply Finset.sum_le_sum
          intro p _
          exact mul_le_mul_of_nonneg_left ((hpath p).1 hs).2 (hweight p)
        _ = arcMass flow
              (orderedArcPrefixLT position τ
                (inCut tail head S)) :=
          (hmass _).symm
  · intro hs
    constructor
    · calc
        arcMass flow
            (orderedArcPrefixLE position τ (inCut tail head S)) =
            ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLE position τ
                  (inCut tail head S)) :=
          hmass _
        _ ≤ ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLT position τ
                  (outCut tail head S)) := by
          apply Finset.sum_le_sum
          intro p _
          exact mul_le_mul_of_nonneg_left ((hpath p).2 hs).1 (hweight p)
        _ = arcMass flow
              (orderedArcPrefixLT position τ
                (outCut tail head S)) :=
          (hmass _).symm
    · calc
        arcMass flow
            (orderedArcPrefixLE position τ (outCut tail head S)) =
            ∑ p, weight p *
              arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLE position τ
                  (outCut tail head S)) :=
          hmass _
        _ ≤ ∑ p, weight p *
              (1 + arcMass (fun a => (p.flow a : ℝ))
                (orderedArcPrefixLT position τ
                  (inCut tail head S))) := by
          apply Finset.sum_le_sum
          intro p _
          exact mul_le_mul_of_nonneg_left ((hpath p).2 hs).2 (hweight p)
        _ = value + arcMass flow
              (orderedArcPrefixLT position τ
                (inCut tail head S)) := by
          simp_rw [mul_add, mul_one]
          rw [Finset.sum_add_distrib, hsum, hmass]

/-- Named exact conclusion of PRE at one position threshold. -/
def OrderedPrefixCrossingAt
    (s : V) (value : ℝ) (flow : A → ℝ)
    (position : A → ℕ) (S : Finset V) (τ : ℕ) : Prop :=
  (s ∉ S →
    arcMass flow
        (orderedArcPrefixLE position τ (inCut tail head S)) ≤
      value + arcMass flow
        (orderedArcPrefixLT position τ (outCut tail head S)) ∧
    arcMass flow
        (orderedArcPrefixLE position τ (outCut tail head S)) ≤
      arcMass flow
        (orderedArcPrefixLT position τ (inCut tail head S))) ∧
  (s ∈ S →
    arcMass flow
        (orderedArcPrefixLE position τ (inCut tail head S)) ≤
      arcMass flow
        (orderedArcPrefixLT position τ (outCut tail head S)) ∧
    arcMass flow
        (orderedArcPrefixLE position τ (outCut tail head S)) ≤
      value + arcMass flow
        (orderedArcPrefixLT position τ (inCut tail head S)))

theorem orderedPrefixCrossingAt_of_decomposition
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    (position : A → ℕ)
    (hposition : IsTopologicalArcPosition tail head position)
    (S : Finset V) (τ : ℕ) :
    OrderedPrefixCrossingAt tail head
      s value flow position S τ := by
  unfold OrderedPrefixCrossingAt
  exact ordered_prefix_crossing_inequalities
    tail head hdec position hposition S τ

omit [Fintype V] in
theorem arcMass_mono
    {flow : A → ℝ} (hflow : ∀ a, 0 ≤ flow a)
    {E F : Finset A} (hsub : E ⊆ F) :
    arcMass flow E ≤ arcMass flow F := by
  unfold arcMass
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun a _ _ => hflow a)

omit [Fintype A] [DecidableEq A] in
theorem sum_realEndpointBalance
    (s t : V) (value : ℝ) (R : Finset V) :
    (∑ v ∈ R, realEndpointBalance s t value v) =
      (if s ∈ R then value else 0) -
        if t ∈ R then value else 0 := by
  classical
  unfold realEndpointBalance
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']

/-- Every entering arc in the weak prefix of `S` leaves the corresponding
weak prefix of the complement. -/
theorem inPrefixLE_subset_outsideOutCut
    (rank : V → ℕ) (τ : ℕ) (S : Finset V) :
    arcPrefixLE tail rank τ (inCut tail head S) ⊆
      outCut tail head (outsideVertexPrefix rank τ S) := by
  intro a ha
  have hprefix := (Finset.mem_filter.mp ha).2
  have hcut := (Finset.mem_filter.mp
    (Finset.mem_filter.mp ha).1).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ a, ?_⟩
  constructor
  · simp [outsideVertexPrefix, hcut.1, hprefix]
  · simp [outsideVertexPrefix, hcut.2]

/-- Every arc leaving the weak prefix of the complement is either an
entering arc of `S` or a forward arc internal to that complement.  An arc
entering this prefix must, more specifically, be a strict-prefix exit of
`S`. -/
theorem outsideInCut_subset_outPrefixLT
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    (τ : ℕ) (S : Finset V) :
    inCut tail head (outsideVertexPrefix rank τ S) ⊆
      arcPrefixLT tail rank τ (outCut tail head S) := by
  intro a ha
  have hcut := (Finset.mem_filter.mp ha).2
  have hhead := (Finset.mem_filter.mp hcut.2).2
  have htailRank : rank (tail a) < τ :=
    lt_of_lt_of_le (hrank a) hhead.2
  have htailS : tail a ∈ S := by
    by_contra htailOutside
    have htailPrefix : tail a ∈ outsideVertexPrefix rank τ S := by
      simp [outsideVertexPrefix, htailOutside,
        Nat.le_of_lt htailRank]
    exact hcut.1 htailPrefix
  apply Finset.mem_filter.mpr
  refine ⟨?_, htailRank⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ a, htailS, hhead.1⟩

/-- Every weak-prefix exit of `S` leaves the corresponding weak prefix
inside `S`. -/
theorem outPrefixLE_subset_insideOutCut
    (rank : V → ℕ) (τ : ℕ) (S : Finset V) :
    arcPrefixLE tail rank τ (outCut tail head S) ⊆
      outCut tail head (insideVertexPrefix rank τ S) := by
  intro a ha
  have hprefix := (Finset.mem_filter.mp ha).2
  have hcut := (Finset.mem_filter.mp
    (Finset.mem_filter.mp ha).1).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ a, ?_⟩
  constructor
  · simp [insideVertexPrefix, hcut.1, hprefix]
  · simp [insideVertexPrefix, hcut.2]

/-- Every arc entering the weak prefix inside `S` is a strict-prefix
entering arc of `S`. -/
theorem insideInCut_subset_inPrefixLT
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    (τ : ℕ) (S : Finset V) :
    inCut tail head (insideVertexPrefix rank τ S) ⊆
      arcPrefixLT tail rank τ (inCut tail head S) := by
  intro a ha
  have hcut := (Finset.mem_filter.mp ha).2
  have hhead := (Finset.mem_filter.mp hcut.2).2
  have htailRank : rank (tail a) < τ :=
    lt_of_lt_of_le (hrank a) hhead.2
  have htailOutside : tail a ∉ S := by
    intro htailS
    have htailPrefix : tail a ∈ insideVertexPrefix rank τ S := by
      simp [insideVertexPrefix, htailS, Nat.le_of_lt htailRank]
    exact hcut.1 htailPrefix
  apply Finset.mem_filter.mpr
  refine ⟨?_, htailRank⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ a, htailOutside, hhead.1⟩

/-- The four rank-block prefix-crossing inequalities.

The weak terms include arcs whose tail rank is `τ`; the predecessor terms
use strict rank `< τ`. -/
theorem prefix_crossing_inequalities
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hflow : RealSTFlow tail head s t value flow)
    (hvalue : 0 ≤ value)
    (rank : V → ℕ) (hrank : ∀ a, rank (tail a) < rank (head a))
    (S : Finset V) (τ : ℕ) :
    (s ∉ S →
      arcMass flow (arcPrefixLE tail rank τ (inCut tail head S)) ≤
          value +
            arcMass flow (arcPrefixLT tail rank τ (outCut tail head S)) ∧
      arcMass flow (arcPrefixLE tail rank τ (outCut tail head S)) ≤
          arcMass flow (arcPrefixLT tail rank τ (inCut tail head S))) ∧
    (s ∈ S →
      arcMass flow (arcPrefixLE tail rank τ (inCut tail head S)) ≤
          arcMass flow (arcPrefixLT tail rank τ (outCut tail head S)) ∧
      arcMass flow (arcPrefixLE tail rank τ (outCut tail head S)) ≤
          value +
            arcMass flow (arcPrefixLT tail rank τ (inCut tail head S))) := by
  let outside := outsideVertexPrefix rank τ S
  let inside := insideVertexPrefix rank τ S
  have hOutsideIn :
      arcMass flow (inCut tail head outside) ≤
        arcMass flow (arcPrefixLT tail rank τ (outCut tail head S)) :=
    arcMass_mono hflow.1
      (outsideInCut_subset_outPrefixLT tail head rank hrank τ S)
  have hInOutsideOut :
      arcMass flow (arcPrefixLE tail rank τ (inCut tail head S)) ≤
        arcMass flow (outCut tail head outside) :=
    arcMass_mono hflow.1
      (inPrefixLE_subset_outsideOutCut tail head rank τ S)
  have hInsideIn :
      arcMass flow (inCut tail head inside) ≤
        arcMass flow (arcPrefixLT tail rank τ (inCut tail head S)) :=
    arcMass_mono hflow.1
      (insideInCut_subset_inPrefixLT tail head rank hrank τ S)
  have hOutInsideOut :
      arcMass flow (arcPrefixLE tail rank τ (outCut tail head S)) ≤
        arcMass flow (outCut tail head inside) :=
    arcMass_mono hflow.1
      (outPrefixLE_subset_insideOutCut tail head rank τ S)
  have hOutsideCross :
      arcMass flow (outCut tail head outside) -
          arcMass flow (inCut tail head outside) =
        (if s ∈ outside then value else 0) -
          if t ∈ outside then value else 0 := by
    unfold arcMass
    rw [← crossing_identity tail head flow outside]
    calc
      (∑ v ∈ outside, div tail head flow v) =
          ∑ v ∈ outside, realEndpointBalance s t value v := by
        apply Finset.sum_congr rfl
        intro v _
        exact hflow.2 v
      _ = (if s ∈ outside then value else 0) -
          if t ∈ outside then value else 0 :=
        sum_realEndpointBalance s t value outside
  have hInsideCross :
      arcMass flow (outCut tail head inside) -
          arcMass flow (inCut tail head inside) =
        (if s ∈ inside then value else 0) -
          if t ∈ inside then value else 0 := by
    unfold arcMass
    rw [← crossing_identity tail head flow inside]
    calc
      (∑ v ∈ inside, div tail head flow v) =
          ∑ v ∈ inside, realEndpointBalance s t value v := by
        apply Finset.sum_congr rfl
        intro v _
        exact hflow.2 v
      _ = (if s ∈ inside then value else 0) -
          if t ∈ inside then value else 0 :=
        sum_realEndpointBalance s t value inside
  constructor
  · intro hs
    have hsInside : s ∉ inside := by
      simp [inside, insideVertexPrefix, hs]
    have hInsideBound :
        arcMass flow (outCut tail head inside) ≤
          arcMass flow (inCut tail head inside) := by
      simp [hsInside] at hInsideCross
      split at hInsideCross <;> linarith
    have hOutsideBound :
        arcMass flow (outCut tail head outside) ≤
          value + arcMass flow (inCut tail head outside) := by
      split at hOutsideCross <;> split at hOutsideCross <;> linarith
    constructor <;> linarith
  · intro hs
    have hsOutside : s ∉ outside := by
      simp [outside, outsideVertexPrefix, hs]
    have hOutsideBound :
        arcMass flow (outCut tail head outside) ≤
          arcMass flow (inCut tail head outside) := by
      simp [hsOutside] at hOutsideCross
      split at hOutsideCross <;> linarith
    have hInsideBound :
        arcMass flow (outCut tail head inside) ≤
          value + arcMass flow (inCut tail head inside) := by
      split at hInsideCross <;> split at hInsideCross <;> linarith
    constructor <;> linarith

/-- The rank-block specialization using the rank certificate stored in
the exact K3 instance. -/
theorem K3FractionalFlow.rank_prefix_crossing
    {I : K3Instance tail head}
    (X : K3FractionalFlow tail head I) (i : Commodity3)
    (S : Finset V) (τ : ℕ) :
    ∃ rank : V → ℕ,
      (∀ a, rank (tail a) < rank (head a)) ∧
      ((I.source ∉ S →
        arcMass (X.commodity i)
            (arcPrefixLE tail rank τ (inCut tail head S)) ≤
              I.demand i +
                arcMass (X.commodity i)
                  (arcPrefixLT tail rank τ (outCut tail head S)) ∧
        arcMass (X.commodity i)
            (arcPrefixLE tail rank τ (outCut tail head S)) ≤
              arcMass (X.commodity i)
                (arcPrefixLT tail rank τ (inCut tail head S))) ∧
      (I.source ∈ S →
        arcMass (X.commodity i)
            (arcPrefixLE tail rank τ (inCut tail head S)) ≤
              arcMass (X.commodity i)
                (arcPrefixLT tail rank τ (outCut tail head S)) ∧
        arcMass (X.commodity i)
            (arcPrefixLE tail rank τ (outCut tail head S)) ≤
              I.demand i +
                arcMass (X.commodity i)
                  (arcPrefixLT tail rank τ (inCut tail head S)))) := by
  obtain ⟨rank, hrank⟩ := I.dag
  refine ⟨rank, hrank, ?_⟩
  exact prefix_crossing_inequalities tail head
    ⟨X.nonneg i, X.divergence i⟩ (I.demand_pos i).le
    rank hrank S τ

/-- Exact F10 for the K3 instance. One injective topological total arc
position works simultaneously for every commodity, cut, and threshold.
The path-decomposition witnesses are explicit premises. -/
theorem K3FractionalFlow.prefix_crossing
    {I : K3Instance tail head}
    (X : K3FractionalFlow tail head I)
    (hdec : ∀ i,
      PathDecomposition tail head I.source (I.terminal i)
        (I.demand i) (X.commodity i)) :
    ∃ position : A → ℕ,
      Function.Injective position ∧
      IsTopologicalArcPosition tail head position ∧
      ∀ i S τ,
        OrderedPrefixCrossingAt tail head
          I.source (I.demand i) (X.commodity i)
          position S τ := by
  obtain ⟨rank, hrank⟩ := I.dag
  let position : A → ℕ :=
    topologicalArcPosition (tail := tail) rank
  have hinjective : Function.Injective position := by
    exact topologicalArcPosition_injective
      (tail := tail) rank
  have htopological :
      IsTopologicalArcPosition tail head position := by
    exact topologicalArcPosition_isTopological
      (tail := tail) (head := head) rank hrank
  refine ⟨position, hinjective, htopological, ?_⟩
  intro i S τ
  exact orderedPrefixCrossingAt_of_decomposition
    tail head (hdec i) position htopological S τ

end Msverify
