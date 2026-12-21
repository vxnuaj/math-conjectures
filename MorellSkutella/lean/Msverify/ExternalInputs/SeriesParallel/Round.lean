/-
Construct integer units separately on each block. The source can be
interior, so we prescribe only the other interior balances here.
-/
import Msverify.ExternalInputs.SeriesParallel.Labels
import Msverify.ExternalInputs.SeriesParallel.Blocks

namespace Msverify.SeriesParallel

noncomputable section

variable {V A I : Type*} [DecidableEq V] [DecidableEq A] [Fintype I] [DecidableEq I]
  {tail head : A → V} {s p m q v : V} {t : I → V} {x : A → ℝ} {d : I → ℝ} {D : ℝ}
  {U W : Finset V} {F G : Finset A} {P Q S : Multiset I}

def Balanced (tail head : A → V) (s : V) (t : I → V) (d : I → ℝ) (x : A → ℝ)
    (U : Finset V) (F : Finset A) : Prop :=
  ∀ v ∈ U, v ≠ s → net tail head F x v = -mass d (atVertex t v)

/-- A witness with prescribed exit labels `S`. Entry labels are output.
Counts are natural numbers. Nonnegative integral arc vectors suffice here
since we extract an actual path of each label at the root. -/
structure Witness (tail head : A → V) (s : V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (x : A → ℝ) (p q : V) (U : Finset V) (F : Finset A) (S : Multiset I) where
  enter : Multiset I
  units : I → A → ℤ
  entry : ∀ i, net tail head F (units i) p = enter.count i
  exit : ∀ i, net tail head F (units i) q = -(S.count i : ℤ)
  inner : ∀ v ∈ U, v ≠ s → ∀ i, net tail head F (units i) v = -((atVertex t v).count i : ℤ)
  bounds : ∀ a ∈ F, (∀ i, 0 ≤ units i a) ∧ |(∑ i, d i * units i a) - x a| < D
  empty : net tail head F x p = 0 → enter = 0
  transfer : s ∉ U → mass d enter - net tail head F x p = mass d S - -net tail head F x q

/-- Where the source is internal the fractional entrance is assumed zero.
Elsewhere the discrepancy at entry equals the discrepancy at exit. -/
def Task (tail head : A → V) (s : V) (t : I → V) (d : I → ℝ) (D : ℝ)
    (x : A → ℝ) (p q : V) (U : Finset V) (F : Finset A) : Prop :=
  Balanced tail head s t d x U F → (s ∈ U → net tail head F x p = 0) →
    ∀ S, Fits d D (-net tail head F x q) S →
      Nonempty (Witness tail head s t d D x p q U F S)

omit [DecidableEq A] in
theorem Witness.fitsEntry (w : Witness tail head s t d D x p q U F S)
    (hD : 0 < D) (hs : s ∈ U → net tail head F x p = 0)
    (h : Fits d D (-net tail head F x q) S) :
    Fits d D (net tail head F x p) w.enter := by
  by_cases hv : s ∈ U
  · rw [w.empty (hs hv),hs hv]
    exact fits_zero hD
  · exact ⟨by rw [w.transfer hv]; exact h.1, w.empty⟩

omit [DecidableEq A] in
theorem arc_task (a : A) (ne : tail a ≠ head a) :
    Task tail head s t d D x (tail a) (head a) ∅ {a} := by
  intro _ _ S hS
  simp [net, ne] at hS
  refine ⟨⟨S, fun i _ => S.count i, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    simp [net, ne.symm]
  · intro i
    simp [net, ne]
  · simp
  · intro b hb
    obtain rfl := Finset.mem_singleton.mp hb
    exact ⟨fun i => Int.natCast_nonneg _, by rw [← mass_count]; exact hS.1⟩
  · simpa [net,ne.symm] using hS.2
  · simp [net,ne,ne.symm]

/-- Glue the unit vectors on disjoint arc sets. -/
def merge (F : Finset A) (f g : I → A → ℤ) : I → A → ℤ :=
  fun i a => if a ∈ F then f i a else g i a

omit [Fintype I] [DecidableEq I] in
theorem merge_net (dg : Disjoint F G) (f g : I → A → ℤ) (i : I) (v : V) :
    net tail head (F ∪ G) (merge F f g i) v =
      net tail head F (f i) v + net tail head G (g i) v :=
  net_merge dg (f i) (g i) v

theorem Witness.merge_bounds {p' q' : V}
    (l : Witness tail head s t d D x p q U F P)
    (r : Witness tail head s t d D x p' q' W G Q) :
    ∀ a ∈ F ∪ G, (∀ i, 0 ≤ merge F l.units r.units i a) ∧
      |(∑ i, d i * merge F l.units r.units i a) - x a| < D := by
  intro a ha
  by_cases hf : a ∈ F
  · simpa only [merge, if_pos hf] using l.bounds a hf
  · simpa only [merge, if_neg hf] using r.bounds a ((Finset.mem_union.mp ha).resolve_left hf)

theorem Witness.merge_inner {p' q' : V}
    (l : Witness tail head s t d D x p q U F P)
    (r : Witness tail head s t d D x p' q' W G Q)
    (L : Block tail head p q U F) (R : Block tail head p' q' W G)
    (dw : Disjoint U W) (dg : Disjoint F G)
    (left : p' ∉ U ∧ q' ∉ U) (right : p ∉ W ∧ q ∉ W)
    (hv : v ∈ U ∪ W) (hne : v ≠ s) (i : I) :
    net tail head (F ∪ G) (merge F l.units r.units i) v = -((atVertex t v).count i : ℤ) := by
  rw [merge_net dg]
  rcases Finset.mem_union.mp hv with hu|hw
  · rw [l.inner v hu hne, R.off _ (ne_of_mem_of_not_mem hu left.1)
      (ne_of_mem_of_not_mem hu left.2) (Finset.disjoint_left.mp dw hu), add_zero]
  · rw [r.inner v hw hne, L.off _ (ne_of_mem_of_not_mem hw right.1)
      (ne_of_mem_of_not_mem hw right.2) (Finset.disjoint_right.mp dw hw), zero_add]

omit [DecidableEq I] in
theorem Balanced.restrict {p' q' : V} {Z : Finset V}
    (h : Balanced tail head s t d x Z (F ∪ G)) (sub : U ∪ W ⊆ Z)
    (L : Block tail head p q U F) (R : Block tail head p' q' W G)
    (dw : Disjoint U W) (dg : Disjoint F G)
    (left : p' ∉ U ∧ q' ∉ U) (right : p ∉ W ∧ q ∉ W) :
    Balanced tail head s t d x U F ∧ Balanced tail head s t d x W G := by
  constructor
  · intro v hu hne
    have h' := h v (sub (Finset.mem_union_left W hu)) hne
    rwa [net_union dg, R.off _ (ne_of_mem_of_not_mem hu left.1)
      (ne_of_mem_of_not_mem hu left.2) (Finset.disjoint_left.mp dw hu), add_zero] at h'
  · intro v hw hne
    have h' := h v (sub (Finset.mem_union_right U hw)) hne
    rwa [net_union dg, L.off _ (ne_of_mem_of_not_mem hw right.1)
      (ne_of_mem_of_not_mem hw right.2) (Finset.disjoint_right.mp dw hw), zero_add] at h'

theorem parallel_task (hD : 0 < D) (hub : ∀ i, d i ≤ D) (hx : ∀ a, 0 ≤ x a)
    (L : Block tail head p q U F) (R : Block tail head p q W G)
    (dw : Disjoint U W) (dg : Disjoint F G)
    (il : Task tail head s t d D x p q U F) (ir : Task tail head s t d D x p q W G) :
    Task tail head s t d D x p q (U ∪ W) (F ∪ G) := by
  intro h hs S hS
  have left := And.intro L.shape.2.1 L.shape.2.2.1
  have right := And.intro R.shape.2.1 R.shape.2.2.1
  obtain ⟨bl,br⟩ := h.restrict (Finset.Subset.refl _) L R dw dg left right
  obtain ⟨la,lb⟩ := L.signs hx
  obtain ⟨ra,rb⟩ := R.signs hx
  have zero (hz : net tail head (F ∪ G) x p = 0) :
      net tail head F x p = 0 ∧ net tail head G x p = 0 := by
    rw [net_union dg] at hz
    constructor <;> linarith
  rw [net_union dg, neg_add] at hS
  obtain ⟨P,Q,rfl,hP,hQ⟩ := hS.split lb rb hD hub
  obtain ⟨l⟩ := il bl (fun h => (zero (hs (Finset.mem_union_left W h))).1) P hP
  obtain ⟨r⟩ := ir br (fun h => (zero (hs (Finset.mem_union_right U h))).2) Q hQ
  refine ⟨⟨l.enter + r.enter, merge F l.units r.units, ?_, ?_, ?_, l.merge_bounds r, ?_, ?_⟩⟩
  · intro i
    rw [merge_net dg, l.entry, r.entry, Multiset.count_add, Nat.cast_add]
  · intro i
    rw [merge_net dg, l.exit, r.exit, Multiset.count_add, Nat.cast_add, neg_add]
  · exact fun _ hv => l.merge_inner r L R dw dg left right hv
  · intro hz
    rw [l.empty (zero hz).1,r.empty (zero hz).2,zero_add]
  · intro hne
    rw [mass_add,mass_add,net_union dg,net_union dg]
    linarith only [l.transfer (fun h => hne (Finset.mem_union_left W h)),
      r.transfer (fun h => hne (Finset.mem_union_right U h))]

theorem series_task [Fintype V] (hD : 0 < D) (hd : ∀ i, 0 < d i) (hx : ∀ a, 0 ≤ x a)
    (L : Block tail head p m U F) (R : Block tail head m q W G)
    (ne : p ≠ q) (hq : q ∉ U) (hp : p ∉ W) (dw : Disjoint U W) (dg : Disjoint F G)
    (il : Task tail head s t d D x p m U F) (ir : Task tail head s t d D x m q W G) :
    Task tail head s t d D x p q (insert m (U ∪ W)) (F ∪ G) := by
  intro h hs S hS
  have left := And.intro L.shape.2.2.1 hq
  have right := And.intro hp R.shape.2.1
  obtain ⟨bl,br⟩ := h.restrict (Finset.subset_insert _ _) L R dw dg left right
  have lp := L.shape.1
  have rq := R.shape.1
  rw [net_union dg, L.off _ ne.symm rq.symm hq, zero_add] at hS
  have start : net tail head (F ∪ G) x p = net tail head F x p := by
    rw [net_union dg, R.off _ lp ne hp, add_zero]
  have zero (hv : s ∈ insert m (U ∪ W)) : net tail head F x p = 0 := by
    rw [← start, hs hv]
  -- A junction distinct from the source absorbs exactly its own labels.
  have junction (hm : m ≠ s) :
      -net tail head F x m = net tail head G x m + mass d (atVertex t m) := by
    have hm' := h m (Finset.mem_insert_self _ _) hm
    rw [net_union dg] at hm'
    linarith only [hm']
  -- If the source is the junction or lies beyond it, the entire
  -- fractional outflow of the left block into the junction is zero.
  have zeroExit (hv : s ∈ insert m W) : -net tail head F x m = 0 := by
    have hnu : s ∉ U := by
      rcases Finset.mem_insert.mp hv with h'|h'
      · exact h'.symm ▸ L.shape.2.2.1
      · exact Finset.disjoint_right.mp dw h'
    have hz := zero (Finset.insert_subset_insert m Finset.subset_union_right hv)
    have hb := L.through x (fun u hu => by
      rw [bl u hu (ne_of_mem_of_not_mem hu hnu)]
      exact neg_nonpos.mpr (mass_nonneg hd _))
    exact le_antisymm (hb.trans_eq hz) (L.signs hx).2
  have sr (hv : s ∈ W) : net tail head G x m = 0 := by
    have hm := (ne_of_mem_of_not_mem hv R.shape.2.1).symm
    linarith only [zeroExit (Finset.mem_insert_of_mem hv), junction hm,
      (R.signs hx).1, mass_nonneg hd (atVertex t m)]
  obtain ⟨r⟩ := ir br sr S hS
  have hT : ∃ T, Fits d D (-net tail head F x m) T ∧
      (m ≠ s → T = r.enter + atVertex t m) := by
    by_cases hm : m = s
    · rw [zeroExit (Finset.mem_insert.mpr (Or.inl hm.symm))]
      exact ⟨0,fits_zero hD,fun h' => (h' hm).elim⟩
    · rw [junction hm]
      exact ⟨_, (r.fitsEntry hD sr hS).shift (R.signs hx).1 hd (atVertex t m), fun _ => rfl⟩
  obtain ⟨T,ht,he⟩ := hT
  obtain ⟨l⟩ := il bl
    (fun hu => zero (Finset.mem_insert_of_mem (Finset.mem_union_left W hu))) T ht
  refine ⟨⟨l.enter,merge F l.units r.units,?_,?_,?_,l.merge_bounds r,?_,?_⟩⟩
  · intro i
    rw [merge_net dg, l.entry, R.off _ lp ne hp, add_zero]
  · intro i
    rw [merge_net dg, r.exit, L.off _ ne.symm rq.symm hq, zero_add]
  · intro v hv hne i
    rcases Finset.mem_insert.mp hv with rfl|hw
    · rw [merge_net dg, l.exit, r.entry, he hne, Multiset.count_add, Nat.cast_add]
      omega
    · exact l.merge_inner r L R dw dg left right hw hne i
  · rw [start]
    exact l.empty
  · intro hv
    have hm : m ≠ s := fun hh => hv (Finset.mem_insert.mpr (Or.inl hh.symm))
    have lt := l.transfer (fun hu => hv (Finset.mem_insert_of_mem (Finset.mem_union_left W hu)))
    have rt := r.transfer (fun hw => hv (Finset.mem_insert_of_mem (Finset.mem_union_right U hw)))
    rw [congrArg (mass d) (he hm),mass_add,junction hm] at lt
    rw [start,net_union dg,L.off _ ne.symm rq.symm hq,zero_add]
    linarith only [lt,rt]

theorem Block.round [Fintype V] (B : Block tail head p q U F)
    (hD : 0 < D) (hd : ∀ i, 0 < d i) (hub : ∀ i, d i ≤ D) (hx : ∀ a, 0 ≤ x a) :
    Task tail head s t d D x p q U F := by
  induction B with
  | arc a ne => exact arc_task a ne
  | series L R ne hq hp dw dg il ir => exact series_task hD hd hx L R ne hq hp dw dg il ir
  | parallel L R dw dg il ir => exact parallel_task hD hub hx L R dw dg il ir

end

end Msverify.SeriesParallel
