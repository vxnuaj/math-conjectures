/-
Reduction from lower counts at most three to lower counts at most two.
The rows here are abstract. In particular, we do not require them to come
from a real-flow window. See LastAnchor.md for the exact scope and proof.
-/
import Msverify.K3.Q2.BlueCompletion

namespace Msverify.K3.Q2.LastAnchor

open JointFractional BlueCompletion

universe v a

/-- Class and lower data for the abstract implication at level j. -/
structure Rows {A : Type*} (T M : A → Prop) (L : A → ℤ) (j : ℤ) : Prop where
  disjoint : ∀ e, T e → ¬ M e
  bounds : ∀ e, 0 ≤ L e ∧ L e ≤ j
  thin : ∀ e, T e → L e = 0
  mid : ∀ e, M e → L e ≤ 1

/-- A universal implication about labelled integral existence. -/
def E (j : ℤ) : Prop :=
  ∀ {V : Type v} {A : Type a} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (s : V) (t : Fin 3 → V)
    (T M : A → Prop) (L : A → ℤ),
    IsRankedDAG tail head → (∀ i, t i ≠ s) → Function.Injective t →
    Rows T M L j → ∀ y, Feasible tail head s t T M L y →
    ∃ p, PathFeasible tail head s t T M L p

variable {V : Type v} {A : Type a} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)
variable {s u : V} {t : Fin 3 → V} {T M : A → Prop} {L : A → ℤ} {y : Fin 3 → A → ℝ}

/-- Allow an empty segment when source and target coincide. Each integer
unit has the required balance and stays within the aggregate support. -/
structure Realization (s : V) (t : Fin 3 → V) (T M : A → Prop)
    (L : A → ℤ) (y : Fin 3 → A → ℝ) (f : Fin 3 → A → ℤ) : Prop where
  nonneg : ∀ i e, 0 ≤ f i e
  balance : ∀ i w, div tail head (f i) w = endpointBalance s (t i) 1 w
  lower : ∀ e, L e ≤ f 0 e + f 1 e + f 2 e
  thin : ∀ e, T e → f 0 e + f 1 e + f 2 e ≤ 1
  mid : ∀ e, M e → f 0 e + f 1 e ≤ 1
  support : ∀ e, (∀ i, y i e = 0) → ∀ i, f i e = 0

variable {tail head}

theorem Realization.paths {f : Fin 3 → A → ℤ}
    (h : Realization tail head s t T M L y f)
    (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s) :
    ∃ p, PathFeasible tail head s t T M L p ∧ ∀ i e, f i e = (p i).flow e := by
  choose p hp using fun i =>
    exists_directedPath_eq_integerUnitFlow tail head (hne i) hdag (f i) (h.nonneg i) (h.balance i)
  refine ⟨p, ⟨?_, ?_, ?_⟩, hp⟩
  · intro e
    simpa only [hp] using h.lower e
  · intro e he
    simpa only [hp] using h.thin e he
  · intro e he
    simpa only [hp] using h.mid e he

omit [DecidableEq A] in
/-- A red unit can cover every lower whose double fits into a three-unit
carrier. There is no acyclicity or distinct-endpoint requirement here. -/
theorem redUnit {N D : A → ℤ}
    (hN : ∀ e, 0 ≤ N e)
    (hdiv : ∀ w, div tail head N w = 3 * endpointBalance s u 1 w)
    (hD : ∀ e, 0 ≤ D e) (hhalf : ∀ e, 2 * D e ≤ N e) :
    ∃ r : A → ℤ, (∀ e, D e ≤ r e ∧ r e ≤ N e) ∧
      ∀ w, div tail head r w = endpointBalance s u 1 w := by
  apply boundedTransshipment_of_cut tail head
  · intro e
    have := hD e
    have := hhalf e
    omega
  · simp [sum_endpointBalance]
  · intro S
    have hcross := crossing_identity tail head N S
    simp_rw [hdiv, ← Finset.mul_sum] at hcross
    have hk : -1 ≤ ∑ w ∈ S, endpointBalance s u 1 w := by
      rw [sum_endpointBalance]
      split_ifs <;> norm_num
    have hout : 0 ≤ ∑ e ∈ outCut tail head S, N e := Finset.sum_nonneg (fun e _ => hN e)
    have hin : 2 * ∑ e ∈ inCut tail head S, D e ≤ ∑ e ∈ inCut tail head S, N e := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun e _ => hhalf e)
    omega

omit [DecidableEq A] in
private theorem empty_unit {b : A → ℝ} (hdag : IsRankedDAG tail head)
    (hb : RealSTFlow tail head s s 1 b) (e : A) : b e = 0 :=
  RealDecomposition.zero_of_zero_div tail head hdag hb.1
    (fun w => by rw [hb.2]; simp [realEndpointBalance]) e

/-- Common-sink rounding, including the case of three empty segments. -/
theorem commonSink (hdag : IsRankedDAG tail head)
    (hf : Feasible tail head s (fun _ => u) T M L y) :
    ∃ f, Realization tail head s (fun _ => u) T M L y f := by
  classical
  by_cases hu : u = s
  · subst u
    have hy (i : Fin 3) (e : A) := empty_unit hdag (hf.unit i) e
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · intro i w
      simp [div, endpointBalance]
    · intro e
      have h := hf.lower e
      simp [hy] at h
      simpa using h
    · simp
    · simp
  let g := fun e => y 0 e + y 1 e + y 2 e
  let b := fun w => 3 * endpointBalance s u 1 w
  have hgn (e : A) : 0 ≤ g e :=
    add_nonneg (add_nonneg ((hf.unit 0).1 e) ((hf.unit 1).1 e)) ((hf.unit 2).1 e)
  have hgd (w : V) : div tail head g w = (b w : ℝ) := by
    have h0 := (hf.unit 0).2 w
    have h1 := (hf.unit 1).2 w
    have h2 := (hf.unit 2).2 w
    simp only [g, b, Int.cast_mul, Int.cast_ofNat, endpointBalance_one_cast, div,
      Finset.sum_add_distrib] at h0 h1 h2 ⊢
    linarith
  obtain ⟨N, hbox, hdiv⟩ := exists_integral_floor_ceil_flow tail head hgn hgd
    (by simp [b, ← Finset.mul_sum, sum_endpointBalance])
  have hn (e : A) : 0 ≤ N e := (Int.floor_nonneg.mpr (hgn e)).trans (hbox e).1
  have hm (e : A) (he : M e) : N e ≤ 2 := by
    have hred := ((hf.unit 2).pathDecomposition tail head hdag hu zero_le_one).flow_le_value
      tail head e
    exact (hbox e).2.trans (Int.ceil_le.mpr (by dsimp [g]; push_cast; linarith [hf.mid e he]))
  let D : A → ℤ := fun e => if M e then max 0 (N e - 1) else 0
  have hDn (e : A) : 0 ≤ D e := by
    unfold D
    split <;> omega
  have hD (e : A) : 2 * D e ≤ N e := by
    have := hn e
    by_cases he : M e
    · have := hm e he
      rw [show D e = max 0 (N e - 1) from if_pos he]
      omega
    · simp [D, he, hn]
  obtain ⟨r, hr, hrd⟩ := redUnit hn hdiv hDn hD
  obtain ⟨R, hR⟩ := exists_directedPath_eq_integerUnitFlow tail head hu hdag r
    (fun e => (hDn e).trans (hr e).1) hrd
  have hbal (w : V) : div tail head N w = allBalance s (fun _ => u) w := by
    rw [hdiv]
    unfold b allBalance
    ring
  obtain ⟨p, hp, hload⟩ := extend_third (t := fun _ => u) hdag (fun _ => hu) hbal R
    (fun e => (hR e).symm.trans_le (hr e).2)
  refine ⟨fun i => (p i).flow, fun i => (p i).flow_nonneg, fun i => (p i).div_flow,
    ?_, ?_, ?_, ?_⟩
  · intro e
    change L e ≤ pathLoad p e
    rw [hload]
    exact (Int.le_floor.mpr (hf.lower e)).trans (hbox e).1
  · intro e he
    change pathLoad p e ≤ 1
    rw [hload]
    exact (hbox e).2.trans (Int.ceil_le.mpr (by simpa [g] using hf.thin e he))
  · intro e he
    have hlo := (hr e).1
    simp only [D, if_pos he, hR] at hlo
    have hs := congrFun hload e
    rw [pathLoad, hp] at hs
    omega
  · intro e he i
    have hz : N e ≤ 0 := (hbox e).2.trans (Int.ceil_le.mpr (by simp [g, he]))
    have hs := congrFun hload e
    rw [pathLoad] at hs
    have := (p 0).flow_nonneg e
    have := (p 1).flow_nonneg e
    have := (p 2).flow_nonneg e
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

omit [Fintype V] [DecidableEq A] in
private theorem div_restrict {G : Type*} [AddCommGroup G]
    {P : A → Prop} [DecidablePred P] (g : A → G) (hz : ∀ e, ¬ P e → g e = 0)
    (w : V) :
    div (fun e : Subtype P => tail e.val) (fun e => head e.val) (fun e => g e.val) w =
      div tail head g w := by
  have hsum (r : A → V) :
      (∑ e : Subtype P, if r e.val = w then g e.val else 0) =
        ∑ e, if r e = w then g e else 0 := by
    have h := Fintype.sum_subtype_add_sum_subtype P (fun e => if r e = w then g e else 0)
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {e // ¬ P e}))
      (fun e _ => by simp [hz e.val e.property]), add_zero] at h
    exact h
  simp only [div, Finset.sum_filter, hsum]

/-- Invoke the universal statement only on the positive aggregate support.
The omitted arcs have lower zero and can be restored with zero flow. -/
theorem onSupport {j : ℤ} (hE : E.{v,a} j)
    (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s) (ht : Function.Injective t)
    (hrows : Rows T M L j) (hf : Feasible tail head s t T M L y) :
    ∃ f, Realization tail head s t T M L y f := by
  classical
  let P := fun e => ¬ ∀ i, y i e = 0
  let d := fun e : Subtype P => tail e.val
  let h := fun e : Subtype P => head e.val
  have hdag' : IsRankedDAG d h := by
    obtain ⟨rank, hr⟩ := hdag
    exact ⟨rank, fun e => hr e.val⟩
  have hf' : Feasible d h s t (fun e => T e.val) (fun e => M e.val)
      (fun e => L e.val) (fun i e => y i e.val) := by
    refine ⟨fun i => ⟨fun e => (hf.unit i).1 e.val, ?_⟩, fun e => hf.lower e.val,
      fun e => hf.thin e.val, fun e => hf.mid e.val⟩
    intro w
    exact (div_restrict (P := P) (tail := tail) (head := head) (y i)
      (fun e he => (not_not.mp he) i) w).trans ((hf.unit i).2 w)
  obtain ⟨p, hp⟩ := hE d h s t (fun e => T e.val) (fun e => M e.val) (fun e => L e.val)
    hdag' hne ht ⟨fun e => hrows.disjoint e.val, fun e => hrows.bounds e.val,
      fun e => hrows.thin e.val, fun e => hrows.mid e.val⟩ _ hf'
  let f := fun (i : Fin 3) (e : A) => if he : P e then (p i).flow ⟨e, he⟩ else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e
    unfold f
    split
    · exact (p i).flow_nonneg _
    · exact le_rfl
  · intro i w
    rw [← div_restrict (P := P) (f i) (fun e he => dif_neg he)]
    have heq : (fun e : Subtype P => f i e.val) = (p i).flow := by
      funext e
      simp [f, e.property]
    rw [heq]
    exact DirectedPath.div_flow d h (p i) w
  · intro e
    by_cases he : P e
    · simpa [f, he] using hp.lower ⟨e, he⟩
    · have hz : ∀ i, y i e = 0 := not_not.mp he
      have hl := hf.lower e
      simp [hz] at hl
      simpa [f, he] using hl
  · intro e he
    by_cases he' : P e
    · simpa [f, he'] using hp.thin ⟨e, he'⟩ he
    · simp [f, he']
  · intro e he
    by_cases he' : P e
    · simpa [f, he'] using hp.mid ⟨e, he'⟩ he
    · simp [f, he']
  · intro e hz i
    exact dif_neg (show ¬ P e from fun h => h hz)

omit [Fintype V] [DecidableEq A] in
private theorem of_rounding {f : Fin 3 → A → ℤ}
    (hf : Feasible tail head s t T M L y) (hn : ∀ i e, 0 ≤ f i e)
    (hd : ∀ i w, div tail head (f i) w = endpointBalance s (t i) 1 w)
    (hr : Rounded (fun e => y 0 e + y 1 e + y 2 e) (fun e => f 0 e + f 1 e + f 2 e))
    (hm : ∀ e, M e → f 0 e + f 1 e ≤ 1) :
    Realization tail head s t T M L y f := by
  refine ⟨hn, hd, fun e => hr.lower e (L e) (hf.lower e),
    fun e he => hr.upper e 1 (by simpa using hf.thin e he), hm, ?_⟩
  intro e hz i
  have hh := hr.upper e 0 (by simp [hz])
  have := hn 0 e
  have := hn 1 e
  have := hn 2 e
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- When one target is already reached, rounding the other two labels
requires no universal selection hypothesis. -/
theorem atTerminal (hdag : IsRankedDAG tail head) (ht : Function.Injective t)
    (hf : Feasible tail head s t T M L y) (hs : ∃ i, t i = s) :
    ∃ f, Realization tail head s t T M L y f := by
  obtain ⟨i, rfl⟩ := hs
  have hz := empty_unit hdag (hf.unit i)
  fin_cases i
  · obtain ⟨q, r, h⟩ := roundPair tail head hdag (ht.ne (by decide : (1 : Fin 3) ≠ 0))
      (ht.ne (by decide : (2 : Fin 3) ≠ 0)) (hf.unit 1) (hf.unit 2)
    change ∀ e, y 0 e = 0 at hz
    let f : Fin 3 → A → ℤ := ![0, q.flow, r.flow]
    refine ⟨f, of_rounding hf ?_ ?_ ?_ ?_⟩
    · intro j
      fin_cases j
      · exact fun _ => le_rfl
      · exact q.flow_nonneg
      · exact r.flow_nonneg
    · intro j w
      fin_cases j
      · simp [f, div, endpointBalance]
      · exact DirectedPath.div_flow tail head q w
      · exact DirectedPath.div_flow tail head r w
    · simpa [f, hz] using h
    · intro e _
      simpa [f] using q.flow_le_one e
  · obtain ⟨p, r, h⟩ := roundPair tail head hdag (ht.ne (by decide : (0 : Fin 3) ≠ 1))
      (ht.ne (by decide : (2 : Fin 3) ≠ 1)) (hf.unit 0) (hf.unit 2)
    change ∀ e, y 1 e = 0 at hz
    let f : Fin 3 → A → ℤ := ![p.flow, 0, r.flow]
    refine ⟨f, of_rounding hf ?_ ?_ ?_ ?_⟩
    · intro j
      fin_cases j
      · exact p.flow_nonneg
      · exact fun _ => le_rfl
      · exact r.flow_nonneg
    · intro j w
      fin_cases j
      · exact DirectedPath.div_flow tail head p w
      · simp [f, div, endpointBalance]
      · exact DirectedPath.div_flow tail head r w
    · simpa [f, hz] using h
    · intro e _
      simpa [f] using p.flow_le_one e
  · obtain ⟨p, q, h⟩ := roundPair tail head hdag (ht.ne (by decide : (0 : Fin 3) ≠ 2))
      (ht.ne (by decide : (1 : Fin 3) ≠ 2)) (hf.unit 0) (hf.unit 1)
    change ∀ e, y 2 e = 0 at hz
    let f : Fin 3 → A → ℤ := ![p.flow, q.flow, 0]
    refine ⟨f, of_rounding hf ?_ ?_ ?_ ?_⟩
    · intro j
      fin_cases j
      · exact p.flow_nonneg
      · exact q.flow_nonneg
      · exact fun _ => le_rfl
    · intro j w
      fin_cases j
      · exact DirectedPath.div_flow tail head p w
      · exact DirectedPath.div_flow tail head q w
      · simp [f, div, endpointBalance]
    · simpa [f, hz] using h
    · intro e he
      exact h.upper e 1 (by simpa using hf.mid e he)

/-- A masked function extends a restriction by zero. -/
def mask {G : Type*} [Zero G] (P : A → Prop) [DecidablePred P] (g : A → G) (e : A) : G :=
  if P e then g e else 0

omit [Fintype V] [DecidableEq A] in
private theorem masked {s' : V} {t' : Fin 3 → V}
    (P : A → Prop) [DecidablePred P] (hf : Feasible tail head s t T M L y)
    (hu : ∀ i, RealSTFlow tail head s' (t' i) 1 (mask P (y i))) :
    Feasible tail head s' t' T M (mask P L) (fun i => mask P (y i)) := by
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro e
    by_cases he : P e
    · simpa [mask, he] using hf.lower e
    · simp [mask, he]
  · intro e he
    by_cases hx : P e
    · simpa [mask, hx] using hf.thin e he
    · simp [mask, hx]
  · intro e he
    by_cases hx : P e
    · simpa [mask, hx] using hf.mid e he
    · simp [mask, hx]

/-- Every label saturates an arc with lower three. -/
theorem saturated (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (hf : Feasible tail head s t T M L y) {d : A} (hd : L d = 3) :
    ∀ i, y i d = 1 := by
  have hlow := hf.lower d
  rw [hd] at hlow
  norm_num at hlow
  have h0 := (hf.unit_paths hdag hne 0).2 d
  have h1 := (hf.unit_paths hdag hne 1).2 d
  have h2 := (hf.unit_paths hdag hne 2).2 d
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

variable {S : Finset V} {d : A}

/-- A predecessor-closed set with a saturated exiting arc separates the
unit's endpoints. All other exiting arcs have zero flow. -/
theorem isolate {b : A → ℝ}
    (hdown : ∀ e, head e ∈ S → tail e ∈ S) (hd : tail d ∈ S) (hd' : head d ∉ S)
    (hb : RealSTFlow tail head s u 1 b) (hload : b d = 1) :
    s ∈ S ∧ u ∉ S ∧ ∀ e, tail e ∈ S → head e ∉ S → e ≠ d → b e = 0 := by
  have hin : inCut tail head S = ∅ := by
    ext e
    simp only [inCut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun h => h.1 (hdown e h.2)
  have hdout : d ∈ outCut tail head S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hd'⟩
  have hcut := crossing_identity tail head b S
  simp_rw [hb.2] at hcut
  rw [sum_realEndpointBalance, hin, Finset.sum_empty, sub_zero,
    ← Finset.sum_erase_add _ b hdout, hload] at hcut
  have hn : 0 ≤ ∑ e ∈ (outCut tail head S).erase d, b e :=
    Finset.sum_nonneg (fun e _ => hb.1 e)
  have hs : s ∈ S := by
    by_contra h
    rw [if_neg h] at hcut
    split at hcut <;> linarith
  rw [if_pos hs] at hcut
  have hu : u ∉ S := by
    intro h
    rw [if_pos h] at hcut
    linarith
  rw [if_neg hu] at hcut
  have hz : ∑ e ∈ (outCut tail head S).erase d, b e = 0 := by linarith
  refine ⟨hs, hu, fun e he he' hne => ?_⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hb.1 x)).mp hz e
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, he'⟩⟩)

private def step (d e : A) : ℤ := if e = d then 1 else 0

omit [Fintype V] in
private theorem div_step (tail head : A → V) (d : A) (w : V) :
    div tail head (step d) w = endpointBalance (tail d) (head d) 1 w := by
  simp [div, step, endpointBalance, eq_comm]

omit [Fintype V] [DecidableEq A] in
private theorem zero_incident {g : A → ℝ} {w : V}
    (h : ∀ e, tail e = w ∨ head e = w → g e = 0) :
    div tail head g w = 0 := by
  unfold div
  rw [Finset.sum_eq_zero (fun e he => h e (.inl (Finset.mem_filter.mp he).2)),
    Finset.sum_eq_zero (fun e he => h e (.inr (Finset.mem_filter.mp he).2)), sub_zero]

/-- Split at a saturated exit by divergence. The coincident endpoint
convention is exact because both endpoint balance terms remain present. -/
theorem unitSplit {b : A → ℝ}
    (hdown : ∀ e, head e ∈ S → tail e ∈ S) (hd : tail d ∈ S) (hd' : head d ∉ S)
    (hb : RealSTFlow tail head s u 1 b) (hload : b d = 1) :
    RealSTFlow tail head s (tail d) 1 (mask (fun e => head e ∈ S) b) ∧
    RealSTFlow tail head (head d) u 1 (mask (fun e => tail e ∉ S) b) := by
  obtain ⟨hs, hu, hz⟩ := isolate hdown hd hd' hb hload
  let p := mask (fun e => head e ∈ S) b
  let q := mask (fun e => tail e ∉ S) b
  have heq : b = fun e => p e + (step d e : ℝ) + q e := by
    funext e
    by_cases he : e = d
    · subst e
      simp [p, q, mask, step, hd, hd', hload]
    by_cases hx : head e ∈ S
    · simp [p, q, mask, step, he, hx, hdown e hx]
    by_cases ht : tail e ∈ S
    · simp [p, q, mask, step, he, hx, ht, hz e ht hx he]
    · simp [p, q, mask, step, he, hx, ht]
  have hbal (w : V) :
      div tail head p w + realEndpointBalance (tail d) (head d) 1 w + div tail head q w =
        realEndpointBalance s u 1 w := by
    rw [← endpointBalance_one_cast, ← div_step, ← div_intCast, ← hb.2, heq]
    simp only [div, Finset.sum_add_distrib]
    ring
  have hq (w : V) (hw : w ∈ S) : div tail head q w = 0 := by
    apply zero_incident
    intro e he
    have ht : tail e ∈ S := he.elim (fun h => h.symm ▸ hw) (fun h => hdown e (h.symm ▸ hw))
    simp [q, mask, ht]
  have hp (w : V) (hw : w ∉ S) : div tail head p w = 0 := by
    apply zero_incident
    intro e he
    have hh : head e ∉ S := fun h =>
      hw (he.elim (fun eq => eq ▸ hdown e h) (fun eq => eq ▸ h))
    simp [p, mask, hh]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro e
    unfold mask
    split
    · exact hb.1 e
    · exact le_rfl
  · intro w
    change div tail head p w = _
    by_cases hw : w ∈ S
    · have hh : w ≠ head d := fun h => hd' (h ▸ hw)
      have ht : w ≠ u := fun h => hu (h ▸ hw)
      have hx := hbal w
      simp only [hq w hw, realEndpointBalance, if_neg hh, if_neg ht] at hx ⊢
      linarith
    · have hh : w ≠ tail d := fun h => hw (h.symm ▸ hd)
      have ht : w ≠ s := fun h => hw (h.symm ▸ hs)
      simp [hp w hw, realEndpointBalance, hh, ht]
  · intro e
    unfold mask
    split
    · exact hb.1 e
    · exact le_rfl
  · intro w
    change div tail head q w = _
    by_cases hw : w ∈ S
    · have hh : w ≠ head d := fun h => hd' (h ▸ hw)
      have ht : w ≠ u := fun h => hu (h ▸ hw)
      simp [hq w hw, realEndpointBalance, hh, ht]
    · have hh : w ≠ tail d := fun h => hw (h.symm ▸ hd)
      have ht : w ≠ s := fun h => hw (h.symm ▸ hs)
      have hx := hbal w
      simp only [hp w hw, realEndpointBalance, if_neg hh, if_neg ht] at hx ⊢
      linarith

/-- Glue supported integer segments through a lower-three arc. Each label
is conserved even when a segment has zero balance. -/
theorem glue {p q : Fin 3 → A → ℤ}
    (hrows : Rows T M L 3) (hf : Feasible tail head s t T M L y)
    (hdown : ∀ e, head e ∈ S → tail e ∈ S) (hd : tail d ∈ S) (hd' : head d ∉ S)
    (hL : L d = 3) (hsat : ∀ i, y i d = 1)
    (hp : Realization tail head s (fun _ => tail d) T M (mask (fun e => head e ∈ S) L)
      (fun i => mask (fun e => head e ∈ S) (y i)) p)
    (hq : Realization tail head (head d) t T M (mask (fun e => tail e ∉ S) L)
      (fun i => mask (fun e => tail e ∉ S) (y i)) q) :
    ∃ f, Realization tail head s t T M L y f := by
  let f := fun i e => p i e + step d e + q i e
  have hp0 (e : A) (he : head e ∉ S) : ∀ i, p i e = 0 :=
    hp.support e (fun i => by simp [mask, he])
  have hq0 (e : A) (he : tail e ∈ S) : ∀ i, q i e = 0 :=
    hq.support e (fun i => by simp [mask, he])
  have hfd (i : Fin 3) : f i d = 1 := by simp [f, step, hp0 d hd', hq0 d hd]
  have hleft (e : A) (he : e ≠ d) (ht : tail e ∈ S) (i : Fin 3) :
      f i e = p i e := by simp [f, step, he, hq0 e ht]
  have hright (e : A) (he : e ≠ d) (ht : tail e ∉ S) (i : Fin 3) :
      f i e = q i e := by simp [f, step, he, hp0 e (mt (hdown e) ht)]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e
    exact add_nonneg (add_nonneg (hp.nonneg i e) (by unfold step; split <;> norm_num)) (hq.nonneg i e)
  · intro i w
    unfold f
    rw [div_pointwise_add, div_pointwise_add, hp.balance, div_step, hq.balance]
    unfold endpointBalance
    ring
  · intro e
    by_cases he : e = d
    · subst e
      simp [hfd, hL]
    by_cases ht : tail e ∈ S
    · simp only [hleft e he ht]
      by_cases hh : head e ∈ S
      · simpa [mask, hh] using hp.lower e
      · have hz (i : Fin 3) := (isolate hdown hd hd' (hf.unit i) (hsat i)).2.2 e ht hh he
        have hl := hf.lower e
        simp [hz] at hl
        simpa [hp0 e hh] using hl
    · simp only [hright e he ht]
      simpa [mask, ht] using hq.lower e
  · intro e ha
    have he : e ≠ d := fun h => by subst e; have := hrows.thin d ha; omega
    by_cases ht : tail e ∈ S
    · simpa only [hleft e he ht] using hp.thin e ha
    · simpa only [hright e he ht] using hq.thin e ha
  · intro e ha
    have he : e ≠ d := fun h => by subst e; have := hrows.mid d ha; omega
    by_cases ht : tail e ∈ S
    · simpa only [hleft e he ht] using hp.mid e ha
    · simpa only [hright e he ht] using hq.mid e ha
  · intro e hz i
    have he : e ≠ d := fun h => by subst e; linarith [hz 0, hsat 0]
    have hpz := hp.support e (fun j => by simp [mask, hz]) i
    have hqz := hq.support e (fun j => by simp [mask, hz]) i
    simp [f, step, hpz, hqz, he]

/-- A local last-anchor reduction. When the anchor head is a target, the
suffix condition is vacuous. Otherwise a supported realization of just
this one suffix, with its given source, classes and masked lowers, suffices.
No universal existence statement is assumed in this theorem. -/
theorem lastAnchor (hdag : IsRankedDAG tail head) (hne : ∀ i, t i ≠ s)
    (ht : Function.Injective t) (hrows : Rows T M L 3)
    (hf : Feasible tail head s t T M L y) (hthree : ∃ e, L e = 3) :
    ∃ (d : A) (S : Finset V),
      L d = 3 ∧ (∀ i, y i d = 1) ∧
      (∀ e, head e ∈ S → tail e ∈ S) ∧ (∀ e, L e = 3 → tail e ∈ S) ∧
      s ∈ S ∧ (∀ i, t i ∉ S) ∧ head d ∉ S ∧
      let L' := mask (fun e => tail e ∉ S) L
      let y' := fun i => mask (fun e => tail e ∉ S) (y i)
      Rows T M L' 2 ∧ Feasible tail head (head d) t T M L' y' ∧
      (((∀ i, t i ≠ head d) → ∃ q, Realization tail head (head d) t T M L' y' q) →
        ∃ f, Realization tail head s t T M L y f) := by
  obtain ⟨rank, hr⟩ := hdag
  have hdag : IsRankedDAG tail head := ⟨rank, hr⟩
  let D := Finset.univ.filter (fun e => L e = 3)
  have hD : D.Nonempty := by
    obtain ⟨e, he⟩ := hthree
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  obtain ⟨d, hdD, hmax⟩ := Finset.exists_max_image D (fun e => rank (tail e)) hD
  have hL : L d = 3 := (Finset.mem_filter.mp hdD).2
  let S := Finset.univ.filter (fun w => rank w ≤ rank (tail d))
  have hdown (e : A) (he : head e ∈ S) : tail e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hr e).le.trans (Finset.mem_filter.mp he).2⟩
  have hlast (e : A) (he : L e = 3) : tail e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax e
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩
  have hd := hlast d hL
  have hd' : head d ∉ S := by simp [S, hr d]
  have hsat := saturated hdag hne hf hL
  have hi (i : Fin 3) := isolate hdown hd hd' (hf.unit i) (hsat i)
  have hsplit (i : Fin 3) := unitSplit hdown hd hd' (hf.unit i) (hsat i)
  have hf' := masked (s' := head d) (t' := t) (fun e => tail e ∉ S) hf
    (fun i => (hsplit i).2)
  refine ⟨d, S, hL, hsat, hdown, hlast, (hi 0).1, fun i => (hi i).2.1,
    hd', ⟨hrows.disjoint, ?_, ?_, ?_⟩, hf', ?_⟩
  · intro e
    by_cases he : tail e ∈ S
    · simp [mask, he]
    · have hlt := mt (hlast e) he
      have hbound := hrows.bounds e
      simp only [mask, if_pos he]
      omega
  · intro e he
    simp [mask, hrows.thin e he]
  · intro e he
    have := hrows.mid e he
    unfold mask
    split <;> omega
  · intro hsuffix
    obtain ⟨p, hp⟩ := commonSink hdag (masked (s' := s) (t' := fun _ => tail d)
      (fun e => head e ∈ S) hf (fun i => (hsplit i).1))
    have hq : ∃ q, Realization tail head (head d) t T M (mask (fun e => tail e ∉ S) L)
        (fun i => mask (fun e => tail e ∉ S) (y i)) q := by
      by_cases hterm : ∃ i, t i = head d
      · exact atTerminal hdag ht hf' hterm
      · exact hsuffix (fun i hi => hterm ⟨i, hi⟩)
    obtain ⟨q, hq⟩ := hq
    exact glue hrows hf hdown hd hd' hL hsat hp hq

/-- All arcs with positive selected load can be kept in the original
aggregate support, even though E₂ does not ask for this. -/
theorem reduce (hE : E.{v,a} 2) (hdag : IsRankedDAG tail head)
    (hne : ∀ i, t i ≠ s) (ht : Function.Injective t)
    (hrows : Rows T M L 3) (hf : Feasible tail head s t T M L y) :
    ∃ f, Realization tail head s t T M L y f := by
  by_cases hthree : ∃ e, L e = 3
  · obtain ⟨_, _, _, _, _, _, _, _, _, hrows', hf', hsolve⟩ :=
      lastAnchor hdag hne ht hrows hf hthree
    exact hsolve (fun hn => onSupport hE hdag hn ht hrows' hf')
  · have hbound (e : A) : 0 ≤ L e ∧ L e ≤ 2 := by
      have := hrows.bounds e
      have : L e ≠ 3 := fun h => hthree ⟨e, h⟩
      omega
    exact onSupport hE hdag hne ht ⟨hrows.disjoint, hbound, hrows.thin, hrows.mid⟩ hf

/-- Equivalence of two universal abstract existence principles, independent
of their truth values and of any literal window realization. -/
theorem three_iff_two : E.{v,a} 3 ↔ E.{v,a} 2 := by
  constructor
  · intro h V A _ _ _ _ tail head s t T M L hdag hne ht hrows y hf
    have hbound (e : A) : 0 ≤ L e ∧ L e ≤ 3 := by
      have := hrows.bounds e
      omega
    exact h tail head s t T M L hdag hne ht
      ⟨hrows.disjoint, hbound, hrows.thin, hrows.mid⟩ y hf
  · intro h V A _ _ _ _ tail head s t T M L hdag hne ht hrows y hf
    obtain ⟨f, hreal⟩ := reduce h hdag hne ht hrows hf
    obtain ⟨p, hp, _⟩ := hreal.paths hdag hne
    exact ⟨p, hp⟩

end Msverify.K3.Q2.LastAnchor
