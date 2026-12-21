/- From a labelled allocation and a local routing test to simultaneous
paths on the complemented topology. See VisitGraph.md. -/
import Msverify.Counterexample.EmptyGraph
import Msverify.Counterexample.VisitModel

namespace Msverify.VisitGraph

open EmptyGraph EmptyGraph.Node BLRT.Kind
open BLRT (Kind)
open EmptyVisit (Side)
open VisitSplit (Safe Local)

/-- Assign each labelled central demand to one copy. Large positive
error is allowed only on a set containing at most one label. -/
def Allocation : Prop :=
  ∀ {n m : ℕ} (_hn : 0 < n) (_hsize : n ≤ 3 ∨ m ≤ 2)
    (v : Fin n → ℝ) (w : Fin m → ℝ) (_hv : ∀ i, 0 ≤ v i)
    (_hw : ∀ j, 0 < w j) (_hu : ∀ j, w j ≤ 1) (_ht : ∑ i, v i = ∑ j, w j),
    ∃ a : Fin m → Fin n, ∀ i,
      let S := Finset.univ.filter (fun j => a j = i)
      let z := ∑ j ∈ S, w j;
      -(2/3 : ℝ) ≤ z - v i ∧ z - v i ≤ 1 ∧ (z - v i ≤ 2/3 ∨ S.card ≤ 1)

variable {n m : ℕ} {d : Index n m → ℝ} {x : Arc n m → ℝ} {i : Fin n}

/- Balance calculations adapted from EmptyGraph.flow_rows. The same
identities apply to the input and to the entire routing. -/
private structure Rows (d : Index n m → ℝ) (x : Arc n m → ℝ) (i : Fin n) : Prop where
  out : ∀ b, x (side i b short) = d (outer i b) - x (side i (!b) long)
  both : x (side i true middle) + x (side i false middle) = d (mid i)
  A : ∀ b, x (side i b start) = x (side i b stem) + x (side i b short)
  T : ∀ b, x (side i b stem) = x (side i b cross) + x (side i b visit)
  C : ∀ b, x (side i b cross) = x (side i b long) + x (side i b middle)

private theorem sink_load (h : FractionalMultiflow tail head source sink d x)
    (j : Index n m) : incidence x (sink j) = -d j := by
  rw [← divergence, h.2]
  simp [multiflowBalance, realEndpointBalance]

private theorem rows (h : FractionalMultiflow tail head source sink d x) :
    Rows d x i := by
  have he (v) := (divergence x v).symm.trans (h.2 v)
  refine ⟨fun b => eq_sub_of_add_eq (neg_injective (sink_load h (outer i b))),
    neg_injective (sink_load h (mid i)), ?_, ?_, ?_⟩
  · intro b
    have ha := he (top i b)
    simp [incidence, multiflowBalance, realEndpointBalance] at ha
    linarith
  · intro b
    have ht := he (bottom i b)
    simp [incidence, multiflowBalance, realEndpointBalance] at ht
    linarith
  · intro b
    have hc := he (branch i b)
    simp [incidence, multiflowBalance, realEndpointBalance] at hc
    linarith

private theorem safe_arcs {y : Arc n m → ℝ} (h : Input d x)
    (hy : Rows d y i) (b : Bool)
    (hs : Safe (data h i b) (data h i (!b)) (y (side i b long))
      (y (side i (!b) long)) (y (side i b middle)) (y (side i b visit))) :
    ∀ e, |y (side i b e) - x (side i b e)| ≤ 1 := by
  have hx := rows (i := i) h.flow
  have allKinds (P : Kind → Prop) :
      (∀ e, P e) ↔ P start ∧ P short ∧ P stem ∧ P cross ∧ P long ∧ P middle ∧ P visit := by
    refine ⟨fun a => ⟨a _, a _, a _, a _, a _, a _, a _⟩, ?_⟩
    rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ e
    cases e <;> assumption
  rw [allKinds]
  simpa only [hx.A b, hy.A b, hx.T b, hy.T b, hx.C b, hy.C b, hx.out b, hy.out b,
    Safe, Side.start, Side.stem, Side.cross, data, Bool.not_not] using hs

/-- The long choices are indexed by their own side, opposite the side
of their destination. Each central path takes a single labelled visit. -/
private def route (z : Fin n → Bool → Bool) (c : Fin n → Bool)
    (a : Fin m → Fin n) (B : Fin n → Fin m → Bool) :
    Routing tail head source (sink (n := n) (m := m))
  | .inl (i,b) => if z i (!b) then by
      refine ⟨[side i (!b) start, side i (!b) stem, side i (!b) cross, side i (!b) long],
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, tail, head, outer]
    else by
      refine ⟨[side i b start, side i b short], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [side, tail, head, outer]
  | .inr (.inl i) => by
      refine ⟨[side i (c i) start, side i (c i) stem, side i (c i) cross, side i (c i) middle],
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, tail, head, mid]
  | .inr (.inr j) => by
      let i := a j
      let b := B i j
      refine ⟨[side i b start, side i b stem, side i b visit, last j],
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [side, last, tail, head, center]

section Loads
variable (d : Index n m → ℝ) (z : Fin n → Bool → Bool) (c : Fin n → Bool)
    (a : Fin m → Fin n) (B : Fin n → Fin m → Bool)

private theorem load_long (i : Fin n) (b : Bool) :
    routingLoad tail head d (route z c a B) (side i b long) =
      if z i b then d (outer i (!b)) else 0 := by
  unfold routingLoad
  rw [Finset.sum_eq_single (outer i (!b))]
  · cases hz : z i b <;> simp [outer, route, hz, DirectedPath.flow, arcListFlow, side]
  · rintro (⟨k,u⟩|k|j) _ hne
    · cases hz : z k (!u) <;> cases b <;> cases u <;>
        simp_all [route, DirectedPath.flow, arcListFlow, outer, side, ne_comm]
    · simp [route, DirectedPath.flow, arcListFlow, side]
    · simp [route, DirectedPath.flow, arcListFlow, side, last]
  · simp

private theorem load_middle (i : Fin n) (b : Bool) :
    routingLoad tail head d (route z c a B) (side i b middle) =
      if b = c i then d (mid i) else 0 := by
  unfold routingLoad
  rw [Finset.sum_eq_single (mid i)]
  · by_cases hb : b = c i <;> simp [mid, route, hb, DirectedPath.flow, arcListFlow, side]
  · rintro (⟨k,u⟩|k|j) _ hne
    · cases hz : z k (!u) <;> simp [route, hz, DirectedPath.flow, arcListFlow, side]
    · simp [mid] at hne
      simp [route, DirectedPath.flow, arcListFlow, side, Ne.symm hne]
    · simp [route, DirectedPath.flow, arcListFlow, side, last]
  · simp

private theorem load_visit (i : Fin n) (b : Bool) :
    routingLoad tail head d (route z c a B) (side i b visit) =
      ∑ j ∈ Finset.univ.filter (fun j => a j = i), if B i j = b then d (center j) else 0 := by
  have ho (k : Fin n) (u : Bool) : (route z c a B (outer k u)).flow (side i b visit) = 0 := by
    cases hz : z k (!u) <;> simp [outer, route, hz, DirectedPath.flow, arcListFlow, side]
  have hm (k : Fin n) : (route z c a B (mid k)).flow (side i b visit) = 0 := by
    simp [mid, route, DirectedPath.flow, arcListFlow, side]
  unfold outer at ho
  unfold mid at hm
  simp only [routingLoad, Fintype.sum_sum_type, ho, hm, Int.cast_zero,
    mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : a j = i
  · by_cases hb : B i j = b
    · simp [route, DirectedPath.flow, arcListFlow, side, last, center, hi, hb]
    · simp [route, DirectedPath.flow, arcListFlow, side, last, hi, hb, Ne.symm hb]
  · simp [route, DirectedPath.flow, arcListFlow, side, last, hi, Ne.symm hi]

end Loads

/-- Turn the three discrete choices in a single witness into path choices.
The same two long decisions are used in the tests on both sides. -/
private theorem choices (h : Input d x) (S : Finset (Fin m)) (B : Fin m → Bool)
    (hf : VisitSplit.Fits (data h i true) (data h i false) (d (mid i))
      (∑ j ∈ S, if B j then d (center j) else 0)
      (∑ j ∈ S, if B j then 0 else d (center j))) :
    ∃ (z : Bool → Bool) (c : Bool), ∀ b : Bool, Safe (data h i b) (data h i (!b))
      (if z b then d (outer i (!b)) else 0) (if z (!b) then d (outer i b) else 0)
      (if b = c then d (mid i) else 0)
      (∑ j ∈ S, if B j = b then d (center j) else 0) := by
  obtain ⟨u, v, w, hu, hv, hw, ht, hf⟩ := hf
  have pick {a r : ℝ} (hr : r = 0 ∨ r = a) :
      ∃ b : Bool, (if b then a else 0) = r := by
    rcases hr with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨l,el⟩ := pick hu
  obtain ⟨r,er⟩ := pick hv
  obtain ⟨c,ec⟩ := pick hw
  refine ⟨fun b => if b then l else r, c, ?_⟩
  have ef : (if false = c then d (mid i) else 0) = d (mid i) - w := by
    rw [← ec]
    cases c <;> simp
  change (if l then d (outer i false) else 0) = u at el
  change (if r then d (outer i true) else 0) = v at er
  intro b
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, if_false, if_true, el, er, ef]
    have flip (j) : (if B j = false then d (center j) else 0) =
        (if B j then 0 else d (center j)) := by
      cases B j <;> simp
    simp only [flip]
    exact hf
  · have et : (if true = c then d (mid i) else 0) = w := by
      rw [← ec]
      cases c <;> simp
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, el, er, et]
    exact ht

/-- The normalized composition only requires a common upper bound of
one. No demand need attain it. -/
theorem normalized_good (localOK : Local) (allocate : Allocation)
    (hn : 0 < n) (hsize : n ≤ 3 ∨ m ≤ 2) (h : Input d x) :
    ∃ r : Routing tail head source sink, ∀ e, |routingLoad tail head d r e - x e| ≤ 1 := by
  let v (i : Fin n) := (data h i true).v + (data h i false).v
  let w (j : Fin m) := d (center j)
  have hw (j) : 0 < w j := (h.bounds _).1
  have hu (j) : w j ≤ 1 := (h.bounds _).2
  obtain ⟨a, ha⟩ := allocate hn hsize v w
    (fun i => add_nonneg (data h i true).hv (data h i false).hv) hw hu (visit_sum h.flow)
  let S (i : Fin n) := Finset.univ.filter (fun j => a j = i)
  have split (i : Fin n) := localOK (data h i true) (data h i false) (d (mid i))
    (S i) w (rows h.flow).both (h.bounds _).2 hw hu (ha i)
  choose B hB using split
  choose z c hc using (fun i => choices (i := i) h (S i) (B i) (hB i))
  let r := route z c a B
  let y := routingLoad tail head d r
  have hy : FractionalMultiflow tail head source sink d y :=
    routingLoad_is_fractional tail head (fun j => (h.bounds j).1.le) r
  refine ⟨r, ?_⟩
  rintro (⟨i,b,e⟩|j)
  · apply safe_arcs h (rows hy) b _ e
    unfold y r
    rw [load_long, load_long, load_middle, load_visit, Bool.not_not]
    exact hc i b
  · have hxj : x (last j) = d (center j) := neg_injective (sink_load h.flow (center j))
    have hyj : y (last j) = d (center j) := neg_injective (sink_load hy (center j))
    change |y (last j) - x (last j)| ≤ 1
    simp [hxj, hyj]

open C1

/- The relabeling and normalization calculations follow EmptyGraph,
allowing an arbitrary enumeration of all the sinks. -/
private theorem relabel (e : Fin (3*n+m) ≃ Index n m)
    (hx : EquationOne tail head source (sink ∘ e) (d ∘ e) x) :
    FractionalMultiflow tail head source sink d x := by
  have ht : Function.Injective (sink ∘ e) := fun _ _ h => e.injective (Node.sink.inj h)
  have hf := (equationOne_iff ht (by simp)).mp hx
  refine ⟨hf.1, fun v => (hf.2 v).trans ?_⟩
  exact Equiv.sum_comp e (fun i => realEndpointBalance source (sink i) (d i) v)

private theorem normalize_input {D : ℝ} (hD : 0 < D) (hd : ∀ j, 0 < d j ∧ d j ≤ D)
    (hx : FractionalMultiflow tail head source sink d x) :
    Input (fun j => d j / D) (fun a => x a / D) := by
  refine ⟨fun j => ⟨div_pos (hd j).1 hD, (div_le_one hD).mpr (hd j).2⟩,
    fun a => div_nonneg (hx.1 a) hD.le, fun v => ?_⟩
  have h : div tail head (fun a => x a / D) v = div tail head x v / D := by
    simp only [div, Finset.sum_div, sub_div]
  rw [h, hx.2]
  unfold multiflowBalance
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold realEndpointBalance
  split_ifs <;> simp [neg_div]

private theorem copies_pos [NeZero (3*n+m)] (hd : ∀ j, 0 < d j)
    (hx : FractionalMultiflow tail head source sink d x) : 0 < n := by
  by_contra! hn
  obtain rfl : n = 0 := by omega
  have hm : 0 < m := by have := NeZero.ne (3*0+m); omega
  letI : NeZero m := ⟨hm.ne'⟩
  have hpos : 0 < ∑ j : Fin m, d (center j) :=
    Finset.sum_pos (fun j _ => hd (center j)) Finset.univ_nonempty
  rw [← visit_sum hx] at hpos
  simp at hpos

/-- Equation (1) and the actual maximum demand, for every enumeration
of all private and central destinations. -/
theorem good [NeZero (3*n+m)] {u : Fin (3*n+m) → ℝ}
    (localOK : Local) (allocate : Allocation) (hsize : n ≤ 3 ∨ m ≤ 2)
    (e : Fin (3*n+m) ≃ Index n m) (hu : ∀ j, 0 < u j)
    (hx : EquationOne tail head source (sink ∘ e) u x) :
    Good tail head source (sink ∘ e) u x := by
  let d := u ∘ e.symm
  have he : d ∘ e = u := by funext j; simp [d]
  have hd (j) : 0 < d j := hu (e.symm j)
  have hf : FractionalMultiflow tail head source sink d x := relabel e (by rw [he]; exact hx)
  let D := largest u
  have upper (j) : d j ≤ D := Finset.le_sup' u (Finset.mem_univ (e.symm j))
  have hD : 0 < D := (hd (e 0)).trans_le (upper _)
  have h := normalize_input hD (fun j => ⟨hd j, upper j⟩) hf
  obtain ⟨r, hr⟩ := normalized_good localOK allocate (copies_pos hd hf) hsize h
  let p : Routing tail head source (sink ∘ e) := fun j => r (e j)
  refine ⟨p, fun a => ?_⟩
  have hl : routingLoad tail head u p a = routingLoad tail head d r a := by
    rw [← he]
    exact Equiv.sum_comp e (fun i => d i * ((r i).flow a : ℝ))
  rw [hl]
  have hb : |routingLoad tail head d r a - x a| ≤ D := by
    simpa only [routingLoad, div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div,
      abs_div, abs_of_pos hD, div_le_one hD] using hr a
  change x a - D ≤ routingLoad tail head d r a ∧ routingLoad tail head d r a ≤ x a + D
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  constructor <;> linarith

/-- Specialization to the labeling of EmptyGraph.original_failure. -/
theorem original_good [NeZero (3*n+m)] (localOK : Local) (allocate : Allocation)
    (hsize : n ≤ 3 ∨ m ≤ 2) (hd : ∀ j, 0 < d j)
    (hx : EquationOne tail head source (sink ∘ labels n m) (d ∘ labels n m) x) :
    Good tail head source (sink ∘ labels n m) (d ∘ labels n m) x :=
  good localOK allocate hsize (labels n m) (fun j => hd (labels n m j)) hx

/-- The lower bounds apply to any failure, with no hypothesis about
the number or nature of isolated obstructions. -/
theorem failure_count [NeZero (3*n+m)] {u : Fin (3*n+m) → ℝ}
    (localOK : Local) (allocate : Allocation) (e : Fin (3*n+m) ≃ Index n m)
    (hu : ∀ j, 0 < u j) (hx : EquationOne tail head source (sink ∘ e) u x)
    (bad : Fails tail head source (sink ∘ e) u x) :
    4 ≤ n ∧ 3 ≤ m ∧ 15 ≤ 3*n+m := by
  have h : ¬ (n ≤ 3 ∨ m ≤ 2) := fun hsize =>
    (fails_iff.mp bad) (good localOK allocate hsize e hu hx)
  omega

end Msverify.VisitGraph
