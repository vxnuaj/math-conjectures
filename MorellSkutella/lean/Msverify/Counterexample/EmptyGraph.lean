/- The empty-copy obstruction on the complemented topology with independent
counts of copies and central destinations. For scope and sources see EmptyGraph.md. -/
import Msverify.Counterexample.EmptyVisit
import Msverify.Counterexample.Graph

namespace Msverify.EmptyGraph

open EmptyVisit (Side)
open BLRT (Kind kind_sum)

abbrev Index (n m : ℕ) := (Fin n × Bool) ⊕ Fin n ⊕ Fin m

inductive Node (n m : ℕ)
  | source
  | top (i : Fin n) (b : Bool)
  | bottom (i : Fin n) (b : Bool)
  | branch (i : Fin n) (b : Bool)
  | hub
  | sink (j : Index n m)
  deriving DecidableEq, Fintype

abbrev Arc (n m : ℕ) := (Fin n × Bool × Kind) ⊕ Fin m
variable {n m : ℕ}

abbrev side (i : Fin n) (b : Bool) (e : Kind) : Arc n m := Sum.inl (i,b,e)
abbrev last (j : Fin m) : Arc n m := Sum.inr j
abbrev outer (i : Fin n) (b : Bool) : Index n m := Sum.inl (i,b)
abbrev mid (i : Fin n) : Index n m := Sum.inr (Sum.inl i)
abbrev center (j : Fin m) : Index n m := Sum.inr (Sum.inr j)

open Node BLRT.Kind

def tail : Arc n m → Node n m
  | .inl (_,_,start) => source
  | .inl (i,b,short) | .inl (i,b,stem) => top i b
  | .inl (i,b,visit) | .inl (i,b,cross) => bottom i b
  | .inl (i,b,long) | .inl (i,b,middle) => branch i b
  | .inr _ => hub

def head : Arc n m → Node n m
  | .inl (i,b,start) => top i b
  | .inl (i,b,short) => sink (outer i b)
  | .inl (i,b,stem) => bottom i b
  | .inl (i,b,cross) => branch i b
  | .inl (i,b,long) => sink (outer i (!b))
  | .inl (i,_,middle) => sink (mid i)
  | .inl (_,_,visit) => hub
  | .inr j => sink (center j)

def rank : Node n m → ℕ
  | source => 0
  | top .. => 1
  | bottom .. => 2
  | branch .. | hub => 3
  | sink .. => 4

theorem dag : IsRankedDAG (tail (n := n) (m := m)) head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,b,e⟩|j)
  · cases e <;> simp [rank,tail,head]
  · simp [rank,tail,head]

def incidence (y : Arc n m → ℝ) : Node n m → ℝ
  | source => ∑ i, (y (side i true start) + y (side i false start))
  | top i b => y (side i b short) + y (side i b stem) - y (side i b start)
  | bottom i b => y (side i b cross) + y (side i b visit) - y (side i b stem)
  | branch i b => y (side i b long) + y (side i b middle) - y (side i b cross)
  | hub => (∑ j, y (last j)) - ∑ i, (y (side i true visit) + y (side i false visit))
  | sink (.inl (i,b)) => -(y (side i b short) + y (side i (!b) long))
  | sink (.inr (.inl i)) => -(y (side i true middle) + y (side i false middle))
  | sink (.inr (.inr j)) => -y (last j)

theorem divergence (y : Arc n m → ℝ) (v : Node n m) :
    div tail head y v = incidence y v := by
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|_|(⟨i,b⟩|i|j) <;>
    (try cases b) <;>
    simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      kind_sum,tail,head,side,last,outer,mid,center,incidence,Finset.sum_add_distrib]

variable {d : Index n m → ℝ} {x : Arc n m → ℝ} {i : Fin n}

/-- Demands are positive and bounded by one. No equality, symmetry or support
conditions are imposed on the data. -/
structure Input (d : Index n m → ℝ) (x : Arc n m → ℝ) : Prop where
  bounds : ∀ j, 0 < d j ∧ d j ≤ 1
  flow : FractionalMultiflow tail head source sink d x

/-- Index the outer destinations here by the side of their long arc. -/
def slot (i : Fin n) : Bool ⊕ Unit → Index n m
  | .inl b => outer i (!b)
  | .inr _ => mid i

abbrev Routes (m : ℕ) (i : Fin n) :=
  Routing tail head source (sink ∘ slot (m := m) i)

/-- Only the three local paths contribute. Both visit arcs are included in the test. -/
def Fits (d : Index n m → ℝ) (x : Arc n m → ℝ) (D : ℝ) (i : Fin n) : Prop :=
  ∃ r : Routes m i, ∀ b e,
    |routingLoad tail head (d ∘ slot i) r (side i b e) - x (side i b e)| ≤ D

/-- Balances needed for one copy. Also valid for its isolated routing. -/
private structure Rows (d : Index n m → ℝ) (x : Arc n m → ℝ) (i : Fin n) : Prop where
  out : ∀ b, x (side i b short) + x (side i (!b) long) = d (outer i b)
  both : x (side i true middle) + x (side i false middle) = d (mid i)
  A : ∀ b, x (side i b start) = x (side i b stem) + x (side i b short)
  T : ∀ b, x (side i b stem) = x (side i b cross) + x (side i b visit)
  C : ∀ b, x (side i b cross) = x (side i b long) + x (side i b middle)

private theorem flow_rows (h : FractionalMultiflow tail head source sink d x) :
    Rows d x i := by
  have he (v) := (divergence x v).symm.trans (h.2 v)
  have hs (j) : incidence x (sink j) = - d j := by
    rw [he]; simp [multiflowBalance,realEndpointBalance]
  refine ⟨fun b => neg_injective (hs (outer i b)),neg_injective (hs (mid i)),?_,?_,?_⟩
  · intro b
    have ha := he (top i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at ha
    linarith
  · intro b
    have ht := he (bottom i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at ht
    linarith
  · intro b
    have hc := he (branch i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at hc
    linarith

theorem visit_sum (h : FractionalMultiflow tail head source sink d x) :
    ∑ i, (x (side i true visit) + x (side i false visit)) = ∑ j, d (center j) := by
  have he (v) := (divergence x v).symm.trans (h.2 v)
  have hl (j : Fin m) : x (last j) = d (center j) := by
    have hs := he (sink (center j))
    simpa [incidence,center,multiflowBalance,realEndpointBalance] using hs
  have hh := he hub
  simp [incidence,hl,multiflowBalance,realEndpointBalance] at hh
  exact (sub_eq_zero.mp hh).symm

/-- Extract the numerical side from the given arc vector. -/
noncomputable def data (h : Input d x) (i : Fin n) (b : Bool) : Side where
  d := d (outer i (!b))
  l := x (side i b long)
  f := x (side i b middle)
  v := x (side i b visit)
  hd := (h.bounds _).1
  hu := (h.bounds _).2
  hl := h.flow.1 _
  hld := by
    have he := (flow_rows (i := i) h.flow).out (!b)
    rw [Bool.not_not] at he
    linarith [h.flow.1 (side i (!b) short)]
  hf := h.flow.1 _
  hv := h.flow.1 _

private noncomputable abbrev localLoad (d : Index n m → ℝ) (r : Routes m i) :=
  routingLoad tail head (d ∘ slot i) r

private theorem local_rows (r : Routes m i) : Rows d (localLoad d r) i := by
  have he (v) := (divergence (localLoad d r) v).symm.trans
    (div_routingLoad tail head (d ∘ slot i) r v)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b
    have hs := he (sink (outer i b))
    apply neg_injective
    cases b <;> simpa [multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      incidence,slot,outer,mid] using hs
  · have hs := he (sink (mid i))
    apply neg_injective
    simpa [multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      incidence,slot,outer,mid] using hs
  · intro b
    have ha := he (top i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at ha
    linarith
  · intro b
    have ht := he (bottom i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at ht
    linarith
  · intro b
    have hc := he (branch i b)
    simp [incidence,multiflowBalance,realEndpointBalance] at hc
    linarith

theorem no_visit (h : Input d x) (r : Routes m i) (b : Bool) :
    routingLoad tail head (d ∘ slot i) r (side i b visit) = 0 := by
  have he (v) := (divergence (localLoad d r) v).symm.trans
    (div_routingLoad tail head (d ∘ slot i) r v)
  have hl (j : Fin m) : localLoad d r (last j) = 0 := by
    have hs := he (sink (center j))
    simpa [incidence,center,multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      slot,outer,mid] using hs
  have hh := he hub
  simp [incidence,hl,multiflowBalance,realEndpointBalance] at hh
  have nn (a) : 0 ≤ localLoad d r a :=
    routingLoad_nonneg tail head (fun j => (h.bounds (slot i j)).1.le) r a
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    add_nonneg (nn (side j true visit)) (nn (side j false visit)))).mp hh i (Finset.mem_univ _)
  change localLoad d r _ = 0
  cases b <;> linarith [nn (side i true visit),nn (side i false visit)]

private theorem slot_injective : Function.Injective (slot (m := m) i) := by
  rintro (b|⟨⟩) (c|⟨⟩) <;> simp [slot,outer,mid]

/-- An incoming arc at a sink receives contributions only from that sink's
own path. This needs no comparison between different demands. -/
private theorem final_load {I : Type} [Fintype I] {t : I → Index n m}
    (ht : Function.Injective t) (d : Index n m → ℝ)
    (r : Routing tail head source (sink ∘ t)) (j : I) {a : Arc n m}
    (ha : head a = sink (t j)) :
    routingLoad tail head (d ∘ t) r a = d (t j) * (r j).flow a := by
  have hempty : Finset.univ.filter (fun e : Arc n m => tail e = sink (t j)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    rintro (⟨i,b,e⟩|u)
    · cases e <;> simp [tail]
    · simp [tail]
  unfold routingLoad
  rw [Finset.sum_eq_single j]
  · rfl
  · intro k _ hkj
    have h := DirectedPath.div_flow tail head (r k) (sink (t j))
    rw [div,hempty] at h
    simp [endpointBalance,ht.eq_iff,hkj.symm] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => (r k).flow_nonneg e)).mp h
    rw [hz a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)]
    simp
  · simp

private theorem indivisible {I : Type} [Fintype I] {t : I → Index n m}
    (ht : Function.Injective t) (d : Index n m → ℝ)
    (r : Routing tail head source (sink ∘ t)) (j : I) {a : Arc n m}
    (ha : head a = sink (t j)) :
    routingLoad tail head (d ∘ t) r a = 0 ∨ routingLoad tail head (d ∘ t) r a = d (t j) := by
  rw [final_load ht d r j ha]
  rcases (r j).flow_eq_zero_or_one a with he|he <;> rw [he] <;> simp

private theorem safe_iff {y : Arc n m → ℝ} (h : Input d x) (hy : Rows d y i)
    (b : Bool) (hv : y (side i b visit) = 0) :
    (∀ e, |y (side i b e) - x (side i b e)| ≤ 1) ↔
    (data h i b).safe (data h i (!b)) (y (side i b long))
      (y (side i (!b) long)) (y (side i b middle)) := by
  have hx := flow_rows (i := i) h.flow
  have hs (z : Arc n m → ℝ) (hz : Rows d z i) :
      z (side i b short) = d (outer i b) - z (side i (!b) long) :=
    eq_sub_of_add_eq (hz.out b)
  have allKinds (P : Kind → Prop) :
      (∀ e, P e) ↔ P start ∧ P short ∧ P stem ∧ P cross ∧ P long ∧ P middle ∧ P visit := by
    refine ⟨fun a => ⟨a _,a _,a _,a _,a _,a _,a _⟩,?_⟩
    rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ e
    cases e <;> assumption
  rw [allKinds]
  simp only [hx.A b,hy.A b,hx.T b,hy.T b,hx.C b,hy.C b,hs _ hx,hs _ hy,hv,
    add_zero,Side.safe,Side.start,Side.stem,Side.cross,data,Bool.not_not]

private theorem numerical_of_routes {y : Arc n m → ℝ} (h : Input d x) (hy : Rows d y i)
    (hv : ∀ b, y (side i b visit) = 0)
    (hl : ∀ b, y (side i b long) = 0 ∨ y (side i b long) = d (outer i (!b)))
    (hm : y (side i true middle) = 0 ∨ y (side i true middle) = d (mid i))
    (he : ∀ b e, |y (side i b e) - x (side i b e)| ≤ 1) :
    (data h i true).fits (data h i false) (d (mid i)) := by
  have ht := (safe_iff h hy true (hv true)).mp (he true)
  have hf := (safe_iff h hy false (hv false)).mp (he false)
  rcases hm with hm|hm
  · have hz : y (side i false middle) = d (mid i) := by linarith [hy.both]
    rw [hm] at ht
    rw [hz] at hf
    exact Or.inr ⟨_,_,hl false,hl true,hf,ht⟩
  · have hz : y (side i false middle) = 0 := by linarith [hy.both]
    rw [hm] at ht
    rw [hz] at hf
    exact Or.inl ⟨_,_,hl true,hl false,ht,hf⟩

private def choosePaths (i : Fin n) (z : Bool → Bool) (c : Bool) : Routes m i
  | .inl b => if z b then by
      refine ⟨[side i b start,side i b stem,side i b cross,side i b long],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,slot,outer]
    else by
      refine ⟨[side i (!b) start,side i (!b) short],?_,?_,?_,?_,?_,?_⟩ <;>
        simp [side,tail,head,slot,outer]
  | .inr _ => by
      refine ⟨[side i c start,side i c stem,side i c cross,side i c middle],
        ?_,?_,?_,?_,?_,?_⟩ <;> simp [side,tail,head,slot,mid]

private theorem chosen_long (d : Index n m → ℝ) (i : Fin n) (z : Bool → Bool) (c b : Bool) :
    localLoad d (choosePaths i z c) (side i b long) = if z b then d (outer i (!b)) else 0 := by
  unfold localLoad
  rw [final_load slot_injective d _ (.inl b) rfl]
  cases hz : z b <;> simp [choosePaths,hz,DirectedPath.flow,arcListFlow,slot,side]

private theorem chosen_middle (d : Index n m → ℝ) (i : Fin n) (z : Bool → Bool) (c b : Bool) :
    localLoad d (choosePaths i z c) (side i b middle) = if b = c then d (mid i) else 0 := by
  unfold localLoad
  rw [final_load slot_injective d _ (.inr ()) rfl]
  by_cases hb : b = c <;> simp [choosePaths,hb,DirectedPath.flow,arcListFlow,slot,side]

private theorem realize (h : Input d x) (b : Bool)
    (ho : (data h i b).oriented (data h i (!b)) (d (mid i))) : Fits d x 1 i := by
  obtain ⟨u,v,hu,hv,hb,hc⟩ := ho
  have pick {a w : ℝ} (hw : w = 0 ∨ w = a) :
      ∃ z : Bool, (if z then a else 0) = w := by
    rcases hw with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨l,el⟩ := pick hu
  obtain ⟨r,er⟩ := pick hv
  let z := fun c : Bool => if c = b then l else r
  let p : Routes m i := choosePaths i z b
  have hl : localLoad d p (side i b long) = u := by
    rw [chosen_long]
    simpa [z,data] using el
  have hr : localLoad d p (side i (!b) long) = v := by
    rw [chosen_long]
    simpa [z,data] using er
  refine ⟨p,fun c => (safe_iff h (local_rows p) c (no_visit h p c)).mpr ?_⟩
  rcases (show c = b ∨ c = (!b) by cases c <;> cases b <;> decide) with rfl|rfl
  · rw [hl,hr,chosen_middle,if_pos rfl]
    exact hb
  · rw [Bool.not_not,hr,hl,chosen_middle,if_neg (by simp)]
    exact hc

/-- Equivalence for all visit loads. The numerical strict-inequality criterion
requires an additional bound on their sum. -/
theorem fits_iff (h : Input d x) (i : Fin n) :
    Fits d x 1 i ↔ (data h i true).fits (data h i false) (d (mid i)) := by
  constructor
  · rintro ⟨r,he⟩
    exact numerical_of_routes h (local_rows r) (no_visit h r)
      (fun b => indivisible slot_injective d r (.inl b) rfl)
      (indivisible slot_injective d r (.inr ()) rfl) he
  · rintro (ho|ho)
    · exact realize h true ho
    · exact realize h false ho

/-- Exact strict tests at a copy whose two fractional visits sum to at most one. -/
theorem criterion (h : Input d x) (i : Fin n)
    (hv : x (side i true visit) + x (side i false visit) ≤ 1) :
    ¬ Fits d x 1 i ↔
      (data h i true).tight (data h i false) (d (mid i)) ∧
      (data h i false).tight (data h i true) (d (mid i)) := by
  rw [fits_iff h]
  exact Side.criterion (flow_rows h.flow).both (h.bounds _).2 hv

theorem visit_floor (h : Input d x) (i : Fin n) (bad : ¬ Fits d x 1 i) :
    (2 : ℝ) / 3 < x (side i true visit) + x (side i false visit) :=
  Side.visit_floor (flow_rows h.flow).both (h.bounds _).2 (mt (fits_iff h i).mpr bad)

theorem count_floor (h : Input d x) (hc : m < n) (bad : ∀ i, ¬ Fits d x 1 i) :
    4 ≤ n ∧ 3 ≤ m ∧ 15 ≤ 3*n + m := by
  have hM (i) : (data h i true).f + (data h i false).f = d (mid i) :=
    (flow_rows h.flow).both
  refine EmptyVisit.count_floor (fun i => data h i true) (fun i => data h i false)
    (fun j => d (center j)) (fun i => (hM i).trans_le (h.bounds _).2)
    (fun j => (h.bounds _).2) (visit_sum h.flow) ?_ hc
  intro i
  rw [hM i]
  exact mt (fits_iff h i).mpr (bad i)

open C1

theorem card_index (n m : ℕ) : Fintype.card (Index n m) = 3*n + m := by
  simp [Index,Fintype.card_sum,Fintype.card_prod]
  omega

noncomputable def labels (n m : ℕ) : Fin (3*n+m) ≃ Index n m :=
  (Fintype.equivFinOfCardEq (card_index n m)).symm

theorem acyclic : Acyclic (tail (n := n) (m := m)) head :=
  (ranked_iff_acyclic _ _).mp dag

theorem distinct : Function.Injective (sink ∘ labels n m) :=
  fun _ _ h => (labels n m).injective (Node.sink.inj h)

theorem off (j : Fin (3*n+m)) : (sink ∘ labels n m) j ≠ source := by simp

private theorem relabel (d : Index n m → ℝ) :
    FractionalMultiflow tail head source (sink ∘ labels n m) (d ∘ labels n m) x ↔
      FractionalMultiflow tail head source sink d x := by
  have eq (v) : multiflowBalance source (sink ∘ labels n m) (d ∘ labels n m) v =
      multiflowBalance source sink d v :=
    Equiv.sum_comp (labels n m) (fun i => realEndpointBalance source (sink i) (d i) v)
  simp only [FractionalMultiflow,eq]

theorem equation_iff :
    EquationOne tail head source (sink ∘ labels n m) (d ∘ labels n m) x ↔
      FractionalMultiflow tail head source sink d x :=
  (equationOne_iff distinct off).trans (relabel d)

private theorem normalize_input {D : ℝ} (hD : 0 < D) (hd : ∀ j, 0 < d j ∧ d j ≤ D)
    (hx : FractionalMultiflow tail head source sink d x) :
    Input (fun j => d j / D) (fun a => x a / D) := by
  refine ⟨fun j => ⟨div_pos (hd j).1 hD,(div_le_one hD).mpr (hd j).2⟩,
    fun a => div_nonneg (hx.1 a) hD.le,fun v => ?_⟩
  have h : div tail head (fun a => x a / D) v = div tail head x v / D := by
    simp only [div,Finset.sum_div,sub_div]
  rw [h,hx.2]
  unfold multiflowBalance
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold realEndpointBalance
  split_ifs <;> simp [neg_div]

private theorem normalize_error {I : Type} [Fintype I] {t : I → Index n m}
    (d : Index n m → ℝ) (x : Arc n m → ℝ) {D : ℝ} (hD : 0 < D)
    (r : Routing tail head source (sink ∘ t)) (a : Arc n m) :
    |routingLoad tail head ((fun j => d j / D) ∘ t) r a - x a / D| ≤ 1 ↔
    |routingLoad tail head (d ∘ t) r a - x a| ≤ D := by
  simp only [routingLoad,Function.comp_apply,div_mul_eq_mul_div,← Finset.sum_div,
    ← sub_div,abs_div,abs_of_pos hD,div_le_one hD]

theorem normalize_fits (d : Index n m → ℝ) (x : Arc n m → ℝ) {D : ℝ}
    (hD : 0 < D) (i : Fin n) :
    Fits (fun j => d j / D) (fun a => x a / D) 1 i ↔ Fits d x D i := by
  unfold Fits
  exact exists_congr fun r => forall_congr' fun b => forall_congr' fun e =>
    normalize_error d x hD r (side i b e)

private theorem largest_upper [NeZero (3*n+m)] (d : Index n m → ℝ) (j : Index n m) :
    d j ≤ largest (d ∘ labels n m) := by
  have h := Finset.le_sup' (d ∘ labels n m) (Finset.mem_univ ((labels n m).symm j))
  rw [Function.comp_apply,Equiv.apply_symm_apply] at h
  exact h

private theorem normalized [NeZero (3*n+m)] (hd : ∀ j, 0 < d j)
    (hx : EquationOne tail head source (sink ∘ labels n m) (d ∘ labels n m) x)
    (bad : ∀ i, ¬ Fits d x (largest (d ∘ labels n m)) i) :
    let D := largest (d ∘ labels n m)
    0 < D ∧ Input (fun j => d j / D) (fun a => x a / D) ∧
      ∀ i, ¬ Fits (fun j => d j / D) (fun a => x a / D) 1 i := by
  have hp := (hd (labels n m 0)).trans_le (largest_upper d _)
  exact ⟨hp,normalize_input hp (fun j => ⟨hd j,largest_upper d j⟩) (equation_iff.mp hx),
    fun i => mt (normalize_fits d x hp i).mp (bad i)⟩

/-- C1 labels, unrestricted positive real demands and the actual largest demand. -/
theorem original_count [NeZero (3*n+m)] (hc : m < n)
    (hd : ∀ j, 0 < d j)
    (hx : EquationOne tail head source (sink ∘ labels n m) (d ∘ labels n m) x)
    (bad : ∀ i, ¬ Fits d x (largest (d ∘ labels n m)) i) :
    4 ≤ n ∧ 3 ≤ m ∧ 15 ≤ 3*n + m := by
  obtain ⟨_,h,hb⟩ := normalized hd hx bad
  exact count_floor h hc hb

private theorem empty_index (hc : m < n)
    (r : Routing tail head source (sink ∘ labels n m)) (d : Index n m → ℝ) :
    ∃ i, ∀ b, routingLoad tail head (d ∘ labels n m) r (side i b visit) = 0 := by
  let c := intRoutingLoad tail head (fun _ => 1) r
  have nn (a) : 0 ≤ c a :=
    Finset.sum_nonneg (fun j _ => mul_nonneg zero_le_one ((r j).flow_nonneg a))
  have f : FractionalMultiflow tail head source sink (fun _ : Index n m => (1 : ℝ))
      (fun a => (c a : ℝ)) := by
    apply (relabel _).mp
    have he : (fun a => (c a : ℝ)) = routingLoad tail head (fun _ => (1 : ℝ)) r := by
      funext a
      simp [c,intRoutingLoad,routingLoad]
    rw [he]
    exact routingLoad_is_fractional tail head (fun _ => zero_le_one) r
  have total : ∑ i, (c (side i true visit) + c (side i false visit)) = (m : ℤ) := by
    have h := visit_sum f
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  have missing : ∃ i, c (side i true visit) + c (side i false visit) < 1 := by
    by_contra! he
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
    rw [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    omega
  obtain ⟨i,hi⟩ := missing
  refine ⟨i,fun b => ?_⟩
  have hz : c (side i b visit) = 0 := by
    have ht := nn (side i true visit)
    have hf := nn (side i false visit)
    cases b <;> omega
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg zero_le_one ((r j).flow_nonneg (side i b visit)))).mp hz
  apply Finset.sum_eq_zero
  intro j hj
  have hh := hz' j hj
  rw [one_mul] at hh
  rw [hh]
  simp

/-- Sufficiency for global failure. No converse is asserted. -/
theorem original_failure [NeZero (3*n+m)] (hc : m < n)
    (hd : ∀ j, 0 < d j)
    (hx : EquationOne tail head source (sink ∘ labels n m) (d ∘ labels n m) x)
    (bad : ∀ i, ¬ Fits d x (largest (d ∘ labels n m)) i) :
    Fails tail head source (sink ∘ labels n m) (d ∘ labels n m) x := by
  obtain ⟨hp,h,hb⟩ := normalized hd hx bad
  rw [fails_iff]
  rintro ⟨r,hr⟩
  let u := fun j => d j / largest (d ∘ labels n m)
  obtain ⟨i,hi⟩ := empty_index hc r u
  have hf := (relabel u).mp (routingLoad_is_fractional tail head
    (demand := u ∘ labels n m) (fun j => (h.bounds (labels n m j)).1.le) r)
  have unit (a : Arc n m) (k : Index n m) (ha : head a = sink k) :
      routingLoad tail head (u ∘ labels n m) r a = 0 ∨
      routingLoad tail head (u ∘ labels n m) r a = u k := by
    have h' := indivisible (labels n m).injective u r ((labels n m).symm k)
      (a := a) (by rw [Equiv.apply_symm_apply,ha])
    rw [Equiv.apply_symm_apply] at h'
    exact h'
  apply hb i
  apply (fits_iff h i).mpr
  refine numerical_of_routes h (flow_rows hf) hi
    (fun b => unit _ _ rfl) (unit _ _ rfl) (fun b e => ?_)
  apply (normalize_error d x hp r (side i b e)).mpr
  obtain ⟨hl,hu⟩ := hr (side i b e)
  rw [abs_le]
  constructor <;> linarith

/-- Repeat one side on both sides of every copy. Central demands are one. -/
noncomputable def sampleDemand (p : Side) : Index n m → ℝ
  | .inl _ => p.d
  | .inr (.inl _) => p.f + p.f
  | .inr (.inr _) => 1

noncomputable def sampleFlow (p : Side) : Arc n m → ℝ
  | .inl (_,_,start) => p.start p
  | .inl (_,_,short) => p.d - p.l
  | .inl (_,_,stem) => p.stem
  | .inl (_,_,cross) => p.cross
  | .inl (_,_,long) => p.l
  | .inl (_,_,middle) => p.f
  | .inl (_,_,visit) => p.v
  | .inr _ => 1

private theorem sample_input (p : Side) (hm : 0 < p.f + p.f ∧ p.f + p.f ≤ 1)
    (hv : (n : ℝ) * (p.v + p.v) = m) :
    Input (sampleDemand (n := n) (m := m) p) (sampleFlow p) := by
  refine ⟨?_,?_,fun v => ?_⟩
  · rintro (_|_|_)
    · exact ⟨p.hd,p.hu⟩
    · exact hm
    · exact ⟨zero_lt_one,le_rfl⟩
  · rintro (⟨i,b,e⟩|j)
    · cases e <;> simp only [sampleFlow,Side.start,Side.stem,Side.cross] <;>
        linarith [p.hl,p.hld,p.hf,p.hv]
    · exact zero_le_one
  rw [divergence]
  have hs (j : Index n m) :
      multiflowBalance source sink (sampleDemand p) (sink j) = -sampleDemand p j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases v with _|⟨i,b⟩|⟨i,b⟩|⟨i,b⟩|_|j
  · simp [incidence,multiflowBalance,realEndpointBalance,Fintype.sum_sum_type,
      sampleDemand,sampleFlow,Side.start,Side.stem,Side.cross]
    linarith
  · simp [incidence,multiflowBalance,realEndpointBalance,sampleFlow,Side.start]
    ring
  · simp [incidence,multiflowBalance,realEndpointBalance,sampleFlow,Side.stem]
  · simp [incidence,multiflowBalance,realEndpointBalance,sampleFlow,Side.cross]
  · simp [incidence,multiflowBalance,realEndpointBalance,sampleFlow]
    linarith
  · rw [hs]
    rcases j with ⟨i,b⟩|i|j <;> simp [incidence,sampleFlow,sampleDemand]

private theorem sample_maximum [NeZero (3*n+m)] (p : Side)
    (h : Input (sampleDemand (n := n) (m := m) p) (sampleFlow p)) (j : Fin m) :
    largest (sampleDemand p ∘ labels n m) = 1 :=
  le_antisymm (Finset.sup'_le _ _ (fun _ _ => (h.bounds _).2))
    (largest_upper (sampleDemand (n := n) p) (center j))

/-- Four copies and three central destinations attain all three count bounds. -/
theorem sharp :
    let d := sampleDemand (n := 4) (m := 3) Side.strictSide
    let x := sampleFlow (n := 4) (m := 3) Side.strictSide
    Input d x ∧ largest (d ∘ labels 4 3) = 1 ∧
      (∀ i, ¬ Fits d x 1 i) ∧ Fails tail head source (sink ∘ labels 4 3) (d ∘ labels 4 3) x := by
  intro d x
  have h : Input d x := sample_input Side.strictSide
    (by norm_num [Side.strictSide]) (by norm_num [Side.strictSide])
  have hm := sample_maximum Side.strictSide h 0
  have hb (i) : ¬ Fits d x 1 i := by
    rw [fits_iff h]
    change ¬ Side.strictSide.fits Side.strictSide (11/32 + 11/32)
    rw [show (11 : ℝ)/32 + 11/32 = 22/32 by norm_num]
    exact Side.strict_test
  refine ⟨h,hm,hb,original_failure (by decide) (fun j => (h.bounds j).1)
    (equation_iff.mpr h.flow) ?_⟩
  rw [hm]
  exact hb

/-- At three copies and two central destinations every copy admits a routing
of its own three local demands within the weak threshold. -/
theorem weak :
    let d := sampleDemand (n := 3) (m := 2) Side.equalitySide
    let x := sampleFlow (n := 3) (m := 2) Side.equalitySide
    Input d x ∧ largest (d ∘ labels 3 2) = 1 ∧ ∀ i, Fits d x 1 i := by
  intro d x
  have h : Input d x := sample_input Side.equalitySide
    (by norm_num [Side.equalitySide]) (by norm_num [Side.equalitySide])
  refine ⟨h,sample_maximum Side.equalitySide h 0,fun i => ?_⟩
  rw [fits_iff h]
  change Side.equalitySide.fits Side.equalitySide (1/3 + 1/3)
  rw [show (1 : ℝ)/3 + 1/3 = 2/3 by norm_num]
  exact Side.equality_test

end Msverify.EmptyGraph
