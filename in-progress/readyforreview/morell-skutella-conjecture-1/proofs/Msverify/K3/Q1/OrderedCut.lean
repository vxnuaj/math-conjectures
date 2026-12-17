/-
# OrderedCut.lean — a lossless finite topological cut order

`OrderedCut` packages every arc crossing a fixed vertex set in the
injective topological order supplied by PRE.  The construction is
independent of Q1's entry/exit alphabets.  Its decomposition lemmas are
the finite bookkeeping needed to turn list prefixes into the weak/strict
arc-prefix sets occurring in `OrderedPrefixCrossingAt`.
-/
import Msverify.K3.Q1.WordSemantics
import Msverify.Foundations.PrefixCrossing

namespace Msverify.K3.Q1

variable {V A : Type*} [Fintype V] [Fintype A]
variable [DecidableEq V] [DecidableEq A]
variable {tail head : A → V}

/-- Every cut-crossing arc, listed exactly once and in increasing
`position` order. -/
structure OrderedCut
    (position : A → ℕ) (S : Finset V) where
  arcs : List A
  injective : Function.Injective position
  nodup : arcs.Nodup
  mem_iff :
    ∀ a, a ∈ arcs ↔
      a ∈ inCut tail head S ∨ a ∈ outCut tail head S
  increasing :
    arcs.Pairwise fun a b => position a < position b

/-- The canonical ordered cut obtained by sorting the crossing finset
with the linear order pulled back along an injective numeric position. -/
noncomputable def OrderedCut.canonical
    (position : A → ℕ) (hinjective : Function.Injective position)
    (S : Finset V) :
    OrderedCut (tail := tail) (head := head) position S := by
  classical
  letI : LinearOrder A := LinearOrder.lift' position hinjective
  let crossing := inCut tail head S ∪ outCut tail head S
  refine {
    arcs := crossing.sort
    injective := hinjective
    nodup := Finset.sort_nodup crossing (· ≤ ·)
    mem_iff := ?_
    increasing := ?_ }
  · intro a
    simp [crossing]
  · have hsorted := Finset.sortedLT_sort crossing
    exact hsorted.pairwise

namespace OrderedCut

/-- Signed contribution of a crossing arc: entering mass is positive
and exiting mass is negative.  Its value away from the cut is immaterial. -/
noncomputable def signedMass
    (flow : A → ℝ) (S : Finset V) (a : A) : ℝ := by
  classical
  exact if a ∈ inCut tail head S then flow a else -flow a

theorem inCut_disjoint_outCut (S : Finset V) :
    Disjoint (inCut tail head S) (outCut tail head S) := by
  classical
  rw [Finset.disjoint_left]
  intro a hin hout
  simp [inCut, outCut] at hin hout
  exact hin.1 hout.1

theorem sum_signedMass
    (flow : A → ℝ) (S : Finset V) (E : Finset A)
    (hcross :
      E ⊆ inCut tail head S ∪ outCut tail head S) :
    ∑ a ∈ E, signedMass (tail := tail) (head := head) flow S a =
      arcMass flow (E ∩ inCut tail head S) -
        arcMass flow (E ∩ outCut tail head S) := by
  classical
  have hpoint :
      ∀ a ∈ E,
        signedMass (tail := tail) (head := head) flow S a =
          (if a ∈ inCut tail head S then flow a else 0) -
            if a ∈ outCut tail head S then flow a else 0 := by
    intro a ha
    have hside := Finset.mem_union.mp (hcross ha)
    rcases hside with hin | hout
    · have hnotout : a ∉ outCut tail head S := by
        exact Finset.disjoint_left.mp (inCut_disjoint_outCut
          (tail := tail) (head := head) S) hin
      simp [signedMass, hin, hnotout]
    · have hnotin : a ∉ inCut tail head S := by
        exact Finset.disjoint_right.mp (inCut_disjoint_outCut
          (tail := tail) (head := head) S) hout
      simp [signedMass, hout, hnotin]
  calc
    ∑ a ∈ E, signedMass (tail := tail) (head := head) flow S a =
        ∑ a ∈ E,
          ((if a ∈ inCut tail head S then flow a else 0) -
            if a ∈ outCut tail head S then flow a else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hpoint a ha
    _ = (∑ a ∈ E,
          if a ∈ inCut tail head S then flow a else 0) -
        ∑ a ∈ E,
          if a ∈ outCut tail head S then flow a else 0 := by
          rw [Finset.sum_sub_distrib]
    _ = arcMass flow (E ∩ inCut tail head S) -
        arcMass flow (E ∩ outCut tail head S) := by
          simp [arcMass, Finset.sum_filter, Finset.filter_eq]

theorem before_lt_pivot
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {before after : List A} {pivot a : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (ha : a ∈ before) :
    position a < position pivot := by
  have hpairs := order.increasing
  rw [hsplit] at hpairs
  exact (List.pairwise_append.mp hpairs).2.2
    a ha pivot (by simp)

theorem pivot_lt_after
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {before after : List A} {pivot a : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (ha : a ∈ after) :
    position pivot < position a := by
  have hpairs := order.increasing
  rw [hsplit] at hpairs
  have htail := (List.pairwise_append.mp hpairs).2.1
  exact (List.pairwise_cons.mp htail).1 a ha

theorem prefixLE_toFinset
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after) :
    (before ++ [pivot]).toFinset =
      orderedArcPrefixLE position (position pivot)
        (inCut tail head S ∪ outCut tail head S) := by
  classical
  ext a
  constructor
  · intro ha
    have hmem : a ∈ before ∨ a = pivot := by
      simpa [or_comm] using ha
    have harcs : a ∈ order.arcs := by
      rw [hsplit]
      rcases hmem with habefore | rfl
      · simp [habefore]
      · simp
    have hcross := (order.mem_iff a).mp harcs
    apply Finset.mem_filter.mpr
    refine ⟨by simpa using hcross, ?_⟩
    rcases hmem with habefore | rfl
    · exact (order.before_lt_pivot hsplit habefore).le
    · exact le_rfl
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    have harcs : a ∈ order.arcs :=
      (order.mem_iff a).mpr (by simpa using hparts.1)
    rw [hsplit] at harcs
    simp only [List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at harcs
    rcases harcs with habefore | rfl | haafter
    · simp [habefore]
    · simp
    · have hgt := order.pivot_lt_after hsplit haafter
      omega

theorem prefixLT_toFinset
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after) :
    before.toFinset =
      orderedArcPrefixLT position (position pivot)
        (inCut tail head S ∪ outCut tail head S) := by
  classical
  ext a
  constructor
  · intro ha
    have haList : a ∈ before := by
      simpa using ha
    have harcs : a ∈ order.arcs := by
      rw [hsplit]
      simp [haList]
    apply Finset.mem_filter.mpr
    exact ⟨by
      simpa using (order.mem_iff a).mp harcs,
      order.before_lt_pivot hsplit haList⟩
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    have harcs : a ∈ order.arcs :=
      (order.mem_iff a).mpr (by simpa using hparts.1)
    rw [hsplit] at harcs
    simp only [List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at harcs
    rcases harcs with habefore | rfl | haafter
    · simpa using habefore
    · omega
    · have hgt := order.pivot_lt_after hsplit haafter
      omega

noncomputable def signedSum
    (flow : A → ℝ) (S : Finset V) (arcs : List A) : ℝ :=
  (arcs.map
    (signedMass (tail := tail) (head := head) flow S)).sum

theorem arcMass_add
    (flow₁ flow₂ : A → ℝ) (E : Finset A) :
    arcMass (fun a => flow₁ a + flow₂ a) E =
      arcMass flow₁ E + arcMass flow₂ E := by
  simp [arcMass, Finset.sum_add_distrib]

theorem arcMass_smul
    (r : ℝ) (flow : A → ℝ) (E : Finset A) :
    arcMass (fun a => r * flow a) E =
      r * arcMass flow E := by
  simp [arcMass, Finset.mul_sum]

theorem signedMass_add
    (flow₁ flow₂ : A → ℝ) (S : Finset V) (a : A) :
    signedMass (tail := tail) (head := head)
        (fun b => flow₁ b + flow₂ b) S a =
      signedMass (tail := tail) (head := head) flow₁ S a +
        signedMass (tail := tail) (head := head) flow₂ S a := by
  classical
  simp only [signedMass]
  split <;> ring

theorem signedMass_smul
    (r : ℝ) (flow : A → ℝ) (S : Finset V) (a : A) :
    signedMass (tail := tail) (head := head)
        (fun b => r * flow b) S a =
      r * signedMass (tail := tail) (head := head) flow S a := by
  classical
  simp only [signedMass]
  split <;> ring

theorem signedSum_add
    (flow₁ flow₂ : A → ℝ) (S : Finset V) (arcs : List A) :
    signedSum (tail := tail) (head := head)
        (fun a => flow₁ a + flow₂ a) S arcs =
      signedSum (tail := tail) (head := head) flow₁ S arcs +
        signedSum (tail := tail) (head := head) flow₂ S arcs := by
  induction arcs with
  | nil => simp [signedSum]
  | cons a rest ih =>
      calc
        signedSum (tail := tail) (head := head)
            (fun b => flow₁ b + flow₂ b) S (a :: rest) =
            signedMass (tail := tail) (head := head)
                (fun b => flow₁ b + flow₂ b) S a +
              signedSum (tail := tail) (head := head)
                (fun b => flow₁ b + flow₂ b) S rest := rfl
        _ = (signedMass (tail := tail) (head := head)
                flow₁ S a +
              signedMass (tail := tail) (head := head)
                flow₂ S a) +
            (signedSum (tail := tail) (head := head)
                flow₁ S rest +
              signedSum (tail := tail) (head := head)
                flow₂ S rest) := by
              rw [signedMass_add, ih]
        _ = _ := by
              change
                _ =
                  (signedMass (tail := tail) (head := head)
                      flow₁ S a +
                    signedSum (tail := tail) (head := head)
                      flow₁ S rest) +
                  (signedMass (tail := tail) (head := head)
                      flow₂ S a +
                    signedSum (tail := tail) (head := head)
                      flow₂ S rest)
              ring

theorem signedSum_smul
    (r : ℝ) (flow : A → ℝ) (S : Finset V) (arcs : List A) :
    signedSum (tail := tail) (head := head)
        (fun a => r * flow a) S arcs =
      r * signedSum (tail := tail) (head := head) flow S arcs := by
  induction arcs with
  | nil => simp [signedSum]
  | cons a rest ih =>
      calc
        signedSum (tail := tail) (head := head)
            (fun b => r * flow b) S (a :: rest) =
            signedMass (tail := tail) (head := head)
                (fun b => r * flow b) S a +
              signedSum (tail := tail) (head := head)
                (fun b => r * flow b) S rest := rfl
        _ = r * signedMass (tail := tail) (head := head)
                flow S a +
              r * signedSum (tail := tail) (head := head)
                flow S rest := by
              rw [signedMass_smul, ih]
        _ = _ := by
              change
                _ =
                  r * (signedMass (tail := tail) (head := head)
                      flow S a +
                    signedSum (tail := tail) (head := head)
                      flow S rest)
              ring

theorem orderedPrefixCrossingAt_add
    {s : V} {value₁ value₂ : ℝ}
    {flow₁ flow₂ : A → ℝ}
    {position : A → ℕ} {S : Finset V} {τ : ℕ}
    (h₁ : OrderedPrefixCrossingAt tail head
      s value₁ flow₁ position S τ)
    (h₂ : OrderedPrefixCrossingAt tail head
      s value₂ flow₂ position S τ) :
    OrderedPrefixCrossingAt tail head
      s (value₁ + value₂) (fun a => flow₁ a + flow₂ a)
      position S τ := by
  unfold OrderedPrefixCrossingAt at h₁ h₂ ⊢
  constructor
  · intro hs
    obtain ⟨h₁in, h₁out⟩ := h₁.1 hs
    obtain ⟨h₂in, h₂out⟩ := h₂.1 hs
    simp_rw [arcMass_add]
    constructor <;> linarith
  · intro hs
    obtain ⟨h₁in, h₁out⟩ := h₁.2 hs
    obtain ⟨h₂in, h₂out⟩ := h₂.2 hs
    simp_rw [arcMass_add]
    constructor <;> linarith

theorem orderedPrefixCrossingAt_smul
    {s : V} {value r : ℝ} {flow : A → ℝ}
    {position : A → ℕ} {S : Finset V} {τ : ℕ}
    (hr : 0 ≤ r)
    (h : OrderedPrefixCrossingAt tail head
      s value flow position S τ) :
    OrderedPrefixCrossingAt tail head
      s (r * value) (fun a => r * flow a)
      position S τ := by
  unfold OrderedPrefixCrossingAt at h ⊢
  constructor
  · intro hs
    obtain ⟨hin, hout⟩ := h.1 hs
    simp_rw [arcMass_smul]
    constructor
    · nlinarith
    · exact mul_le_mul_of_nonneg_left hout hr
  · intro hs
    obtain ⟨hin, hout⟩ := h.2 hs
    simp_rw [arcMass_smul]
    constructor
    · exact mul_le_mul_of_nonneg_left hin hr
    · nlinarith

theorem orderedLE_inter_in
    (position : A → ℕ) (S : Finset V) (τ : ℕ) :
    orderedArcPrefixLE position τ
        (inCut tail head S ∪ outCut tail head S) ∩
          inCut tail head S =
      orderedArcPrefixLE position τ (inCut tail head S) := by
  classical
  ext a
  simp only [orderedArcPrefixLE, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_union]
  aesop

theorem orderedLT_inter_in
    (position : A → ℕ) (S : Finset V) (τ : ℕ) :
    orderedArcPrefixLT position τ
        (inCut tail head S ∪ outCut tail head S) ∩
          inCut tail head S =
      orderedArcPrefixLT position τ (inCut tail head S) := by
  classical
  ext a
  simp only [orderedArcPrefixLT, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_union]
  aesop

theorem orderedLE_inter_out
    (position : A → ℕ) (S : Finset V) (τ : ℕ) :
    orderedArcPrefixLE position τ
        (inCut tail head S ∪ outCut tail head S) ∩
          outCut tail head S =
      orderedArcPrefixLE position τ (outCut tail head S) := by
  classical
  ext a
  simp only [orderedArcPrefixLE, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_union]
  aesop

theorem orderedLT_inter_out
    (position : A → ℕ) (S : Finset V) (τ : ℕ) :
    orderedArcPrefixLT position τ
        (inCut tail head S ∪ outCut tail head S) ∩
          outCut tail head S =
      orderedArcPrefixLT position τ (outCut tail head S) := by
  classical
  ext a
  simp only [orderedArcPrefixLT, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_union]
  aesop

theorem outLE_eq_outLT_at_entry
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {pivot : A} (hpivot : pivot ∈ inCut tail head S) :
    orderedArcPrefixLE position (position pivot)
        (outCut tail head S) =
      orderedArcPrefixLT position (position pivot)
        (outCut tail head S) := by
  classical
  ext a
  constructor
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hparts.1, ?_⟩
    rcases lt_or_eq_of_le hparts.2 with hlt | heq
    · exact hlt
    · have hap : a = pivot := order.injective heq
      subst a
      exact False.elim
        (Finset.disjoint_left.mp
          (inCut_disjoint_outCut
            (tail := tail) (head := head) S)
          hpivot hparts.1)
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hparts.1, hparts.2.le⟩

theorem inLE_eq_inLT_at_exit
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {pivot : A} (hpivot : pivot ∈ outCut tail head S) :
    orderedArcPrefixLE position (position pivot)
        (inCut tail head S) =
      orderedArcPrefixLT position (position pivot)
        (inCut tail head S) := by
  classical
  ext a
  constructor
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hparts.1, ?_⟩
    rcases lt_or_eq_of_le hparts.2 with hlt | heq
    · exact hlt
    · have hap : a = pivot := order.injective heq
      subst a
      exact False.elim
        (Finset.disjoint_left.mp
          (inCut_disjoint_outCut
            (tail := tail) (head := head) S)
          hparts.1 hpivot)
  · intro ha
    have hparts := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hparts.1, hparts.2.le⟩

theorem signedSum_prefix_entry
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    (flow : A → ℝ)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (hpivot : pivot ∈ inCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S (before ++ [pivot]) =
      arcMass flow
          (orderedArcPrefixLE position (position pivot)
            (inCut tail head S)) -
        arcMass flow
          (orderedArcPrefixLT position (position pivot)
            (outCut tail head S)) := by
  classical
  let pref := before ++ [pivot]
  have hpref : pref <+: order.arcs := by
    refine ⟨after, ?_⟩
    rw [hsplit]
    simp [pref, List.append_assoc]
  have hnodup : pref.Nodup :=
    order.nodup.sublist hpref.sublist
  have hcross :
      pref.toFinset ⊆
        inCut tail head S ∪ outCut tail head S := by
    intro a ha
    simpa only [Finset.mem_union] using
      (order.mem_iff a).mp
        (by
          apply hpref.mem
          simpa using ha)
  have hsum :=
    sum_signedMass (tail := tail) (head := head)
      flow S pref.toFinset hcross
  rw [order.prefixLE_toFinset hsplit] at hsum
  rw [orderedLE_inter_in, orderedLE_inter_out,
    order.outLE_eq_outLT_at_entry hpivot] at hsum
  unfold signedSum
  rw [← List.sum_toFinset _ hnodup]
  change pref.toFinset.sum
      (signedMass (tail := tail) (head := head) flow S) = _
  dsimp [pref]
  rw [order.prefixLE_toFinset hsplit]
  exact hsum

theorem signedSum_prefix_exit
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    (flow : A → ℝ)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (hpivot : pivot ∈ outCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S (before ++ [pivot]) =
      arcMass flow
          (orderedArcPrefixLT position (position pivot)
            (inCut tail head S)) -
        arcMass flow
          (orderedArcPrefixLE position (position pivot)
            (outCut tail head S)) := by
  classical
  let pref := before ++ [pivot]
  have hpref : pref <+: order.arcs := by
    refine ⟨after, ?_⟩
    rw [hsplit]
    simp [pref, List.append_assoc]
  have hnodup : pref.Nodup :=
    order.nodup.sublist hpref.sublist
  have hcross :
      pref.toFinset ⊆
        inCut tail head S ∪ outCut tail head S := by
    intro a ha
    simpa only [Finset.mem_union] using
      (order.mem_iff a).mp
        (by
          apply hpref.mem
          simpa using ha)
  have hsum :=
    sum_signedMass (tail := tail) (head := head)
      flow S pref.toFinset hcross
  rw [order.prefixLE_toFinset hsplit] at hsum
  rw [orderedLE_inter_in, orderedLE_inter_out,
    order.inLE_eq_inLT_at_exit hpivot] at hsum
  unfold signedSum
  rw [← List.sum_toFinset _ hnodup]
  change pref.toFinset.sum
      (signedMass (tail := tail) (head := head) flow S) = _
  dsimp [pref]
  rw [order.prefixLE_toFinset hsplit]
  exact hsum

theorem signed_prefix_entry_le
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (hpivot : pivot ∈ inCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S (before ++ [pivot]) ≤
      if s ∈ S then 0 else value := by
  rw [order.signedSum_prefix_entry flow hsplit hpivot]
  have hp := hpre (position pivot)
  unfold OrderedPrefixCrossingAt at hp
  by_cases hs : s ∈ S
  · simp [hs]
    exact (hp.2 hs).1
  · simp [hs]
    linarith [(hp.1 hs).1]

theorem signed_prefix_exit_lower
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    {before after : List A} {pivot : A}
    (hsplit : order.arcs = before ++ pivot :: after)
    (hpivot : pivot ∈ outCut tail head S) :
    (if s ∈ S then -value else 0) ≤
      signedSum (tail := tail) (head := head)
        flow S (before ++ [pivot]) := by
  rw [order.signedSum_prefix_exit flow hsplit hpivot]
  have hp := hpre (position pivot)
  unfold OrderedPrefixCrossingAt at hp
  by_cases hs : s ∈ S
  · simp [hs]
    linarith [(hp.2 hs).2]
  · simp [hs]
    exact (hp.1 hs).2

theorem signed_interval_exit_to_entry_le
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    {leading middle trailing : List A}
    {exitArc entryArc : A}
    (hsplit :
      order.arcs =
        leading ++ exitArc :: middle ++ entryArc :: trailing)
    (hexit : exitArc ∈ outCut tail head S)
    (hentry : entryArc ∈ inCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S (middle ++ [entryArc]) ≤ value := by
  have hexitSplit :
      order.arcs =
        leading ++ exitArc :: (middle ++ entryArc :: trailing) := by
    simpa [List.append_assoc] using hsplit
  have hentrySplit :
      order.arcs =
        (leading ++ exitArc :: middle) ++ entryArc :: trailing := by
    simpa [List.append_assoc] using hsplit
  have hlow :=
    order.signed_prefix_exit_lower hpre hexitSplit hexit
  have hupp :=
    order.signed_prefix_entry_le hpre hentrySplit hentry
  have hadd :
      signedSum (tail := tail) (head := head)
          flow S ((leading ++ exitArc :: middle) ++ [entryArc]) =
        signedSum (tail := tail) (head := head)
            flow S (leading ++ [exitArc]) +
          signedSum (tail := tail) (head := head)
            flow S (middle ++ [entryArc]) := by
    simp [signedSum, List.map_append, List.sum_append]
    ring
  have hsumle :
      signedSum (tail := tail) (head := head)
          flow S (leading ++ [exitArc]) +
        signedSum (tail := tail) (head := head)
          flow S (middle ++ [entryArc]) ≤
        if s ∈ S then 0 else value := by
    rw [← hadd]
    exact hupp
  by_cases hs : s ∈ S
  · simp [hs] at hlow hsumle
    linarith
  · simp [hs] at hlow hsumle
    linarith

theorem signed_prefix_to_entry_le
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s : V} {value : ℝ} {flow : A → ℝ}
    (hvalue : 0 ≤ value)
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    {before after : List A} {entryArc : A}
    (hsplit : order.arcs = before ++ entryArc :: after)
    (hentry : entryArc ∈ inCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S (before ++ [entryArc]) ≤ value := by
  have h := order.signed_prefix_entry_le hpre hsplit hentry
  by_cases hs : s ∈ S
  · simp [hs] at h
    exact h.trans hvalue
  · simpa [hs] using h

theorem arcs_toFinset
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S) :
    order.arcs.toFinset =
      inCut tail head S ∪ outCut tail head S := by
  classical
  ext a
  simpa only [List.mem_toFinset, Finset.mem_union] using
    order.mem_iff a

theorem signedSum_all
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    (flow : A → ℝ) :
    signedSum (tail := tail) (head := head)
        flow S order.arcs =
      arcMass flow (inCut tail head S) -
        arcMass flow (outCut tail head S) := by
  classical
  have hcross :
      order.arcs.toFinset ⊆
        inCut tail head S ∪ outCut tail head S := by
    rw [order.arcs_toFinset]
  have hsum :=
    sum_signedMass (tail := tail) (head := head)
      flow S order.arcs.toFinset hcross
  rw [order.arcs_toFinset] at hsum
  have hin :
      (inCut tail head S ∪ outCut tail head S) ∩
          inCut tail head S =
        inCut tail head S := by
    ext a
    simp
  have hout :
      (inCut tail head S ∪ outCut tail head S) ∩
          outCut tail head S =
        outCut tail head S := by
    ext a
    simp
  rw [hin, hout] at hsum
  unfold signedSum
  rw [← List.sum_toFinset _ order.nodup]
  change order.arcs.toFinset.sum
      (signedMass (tail := tail) (head := head) flow S) = _
  rw [order.arcs_toFinset]
  exact hsum

theorem signedSum_of_endpoint_balance
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hbalance :
      ∀ v, div tail head flow v =
        realEndpointBalance s t value v) :
    signedSum (tail := tail) (head := head)
        flow S order.arcs =
      (if t ∈ S then value else 0) -
        if s ∈ S then value else 0 := by
  rw [order.signedSum_all]
  have hcross := crossing_identity tail head flow S
  have hdiv :
      (∑ v ∈ S, div tail head flow v) =
        (if s ∈ S then value else 0) -
          if t ∈ S then value else 0 := by
    calc
      (∑ v ∈ S, div tail head flow v) =
          ∑ v ∈ S, realEndpointBalance s t value v := by
            apply Finset.sum_congr rfl
            intro v _
            exact hbalance v
      _ = _ := sum_realEndpointBalance s t value S
  rw [hdiv] at hcross
  unfold arcMass
  linarith

theorem signed_suffix_after_exit_le
    {position : A → ℕ} {S : Finset V}
    (order : OrderedCut (tail := tail) (head := head) position S)
    {s : V} {value terminalMass : ℝ} {flow : A → ℝ}
    (hpre :
      ∀ τ, OrderedPrefixCrossingAt tail head
        s value flow position S τ)
    (hglobal :
      signedSum (tail := tail) (head := head)
          flow S order.arcs =
        terminalMass - if s ∈ S then value else 0)
    {before after : List A} {exitArc : A}
    (hsplit : order.arcs = before ++ exitArc :: after)
    (hexit : exitArc ∈ outCut tail head S) :
    signedSum (tail := tail) (head := head)
        flow S after ≤ terminalMass := by
  have hlower :=
    order.signed_prefix_exit_lower hpre hsplit hexit
  have hsum :
      signedSum (tail := tail) (head := head)
          flow S order.arcs =
        signedSum (tail := tail) (head := head)
            flow S (before ++ [exitArc]) +
          signedSum (tail := tail) (head := head)
            flow S after := by
    rw [hsplit]
    simp [signedSum, List.map_append, List.sum_append,
      List.append_assoc]
    ring
  by_cases hs : s ∈ S
  · simp [hs] at hlower hglobal
    linarith
  · simp [hs] at hlower hglobal
    linarith

end OrderedCut

end Msverify.K3.Q1
