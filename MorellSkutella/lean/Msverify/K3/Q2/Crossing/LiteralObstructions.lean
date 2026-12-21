/-
Why these three abstract counterexamples do not arise as literal Q2
instances. All assertions quantify over every allowed original flow
on the indicated fixed graph with the indicated endpoints.
-/
import Msverify.K3.Q2.Crossing.Obstructions
import Msverify.K3.Q2.LowerThreeAnchor

namespace Msverify.K3.Q2.Crossing

open JointFractional

section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : Fin 3 → V} {tab : V → List (List A)}
  {r : Rules A} {i : Fin 3} {g m : A} {n : ℕ} {b : A → ℝ} {d : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem Table.constant_load (h : Table tail head s t tab)
    (hd : PathDecomposition tail head s (t i) d b) (a : A) (z : ℤ)
    (hall : ∀ l ∈ tab (t i), bit l a = z) : b a = d * (z : ℝ) := by
  obtain ⟨w, _, hsum, heq⟩ := hd
  rw [heq, ← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← bit_eq, hall _ (h.complete p)]

omit [Fintype V] [DecidableEq V] in
theorem Table.load_le (h : Table tail head s t tab)
    (hd : PathDecomposition tail head s (t i) d b)
    (hall : ∀ l ∈ tab (t i), m ∉ l → g ∉ l) : b g ≤ b m := by
  obtain ⟨w, hw, _, heq⟩ := hd
  rw [heq, heq]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (hw p)
  by_cases hm : m ∈ p.arcs
  · rw [(p.flow_eq_one_iff_mem m).mpr hm]
    exact_mod_cast p.flow_le_one g
  · rw [(p.flow_eq_zero_iff_not_mem m).mpr hm,
      (p.flow_eq_zero_iff_not_mem g).mpr (hall _ (h.complete p) hm)]

omit [Fintype V] [DecidableEq V] in
theorem Grid.force_first (h : Grid r tab t m g n) (ht : Table tail head s t tab)
    (hd : PathDecomposition tail head s (t 0) d b) :
    b m = d ∧ b g = d * ((r.lower g - 1 : ℤ) : ℝ) := by
  constructor
  · have hh := ht.constant_load hd m 1
      (fun l hl => by simp [bit, (h.first l hl).1])
    simpa using hh
  · exact ht.constant_load hd g _ (fun l hl => by have := (h.first l hl).2; omega)

variable {I : K3Instance tail head}

/-- Arbitrary demands and arbitrary commodity splits. The designated
mid has at least the largest demand on it. -/
theorem Grid.no_literal_mid (h : Grid r tab t m g n) (ht : Table tail head s t tab)
    (X : K3FractionalFlow tail head I) (hs : I.source = s) (he : I.terminal = t) :
    X.commodity 0 m = I.d1 ∧ I.d1 ≤ X.aggregate m ∧ ¬ X.Mid m := by
  have hd := X.pathDecomposition tail head 0
  rw [hs, he] at hd
  have hx : X.commodity 0 m = I.d1 := (h.force_first ht hd).1
  have ha : I.d1 ≤ X.aggregate m := by
    rw [K3FractionalFlow.aggregate, Fin.sum_univ_three, hx]
    linarith [X.nonneg 1 m, X.nonneg 2 m]
  exact ⟨hx, ha, fun hm => not_lt.mpr (I.d2_le_d1.trans ha) hm.2⟩

/-- Even a weak normalized blue cap suffices to exclude a positive
literal lower on the E1 gate in these graphs. -/
theorem Grid.no_literal_gate (h : Grid r tab t m g n) (ht : Table tail head s t tab)
    (hg : r.lower g = 1) (X : K3FractionalFlow tail head I)
    (hs : I.source = s) (he : I.terminal = t)
    (hweak : X.normalized 0 m + X.normalized 1 m ≤ 1) :
    X.commodity 0 g = 0 ∧ X.commodity 1 g = 0 ∧
      X.aggregate g ≤ I.d3 ∧ X.undiscountedLower g = 0 := by
  have hd := X.pathDecomposition tail head 0
  have hd' := X.pathDecomposition tail head 1
  rw [hs, he] at hd hd'
  obtain ⟨hf, hfg⟩ := h.force_first ht hd
  simp [hg] at hfg
  have heq : X.normalized 0 m = 1 := by
    rw [K3FractionalFlow.normalized, hf, div_self (I.demand_pos 0).ne']
  have hz : X.normalized 1 m = 0 := by linarith [X.normalized_nonneg 1 m]
  have hm : X.commodity 1 m = 0 := by
    exact (div_eq_zero_iff.mp hz).resolve_right (I.demand_pos 1).ne'
  have hbg := ht.load_le hd' h.second
  have hb : X.commodity 1 g = 0 := le_antisymm (hbg.trans_eq hm) (X.nonneg 1 g)
  have ha : X.aggregate g ≤ I.d3 := by
    rw [K3FractionalFlow.aggregate, Fin.sum_univ_three, hfg, hb, add_zero, zero_add]
    exact (X.pathDecomposition tail head 2).flow_le_value tail head g
  refine ⟨hfg, hb, ha, ?_⟩
  by_contra hne
  have hpos : 0 < X.undiscountedLower g :=
    lt_of_le_of_ne (X.undiscountedLower_nonneg g) (Ne.symm hne)
  have hlt := LowerThreeAnchor.positive_lower_aggregate_gt_c X
    (X.pathDecomposition tail head) g hpos
  exact not_lt.mpr (ha.trans I.e3_le_e2) hlt

end

namespace Small

private theorem four_cells {i : Fin 3} {b : Arc → ℝ}
    (hd : PathDecomposition tail head 0 (dest i) 1 b)
    (g : Arc) (k c : ℤ)
    (hc : ∀ l ∈ tab (dest i),
      k * bit l g + c ≤ bit l 9 + bit l 10 + bit l 11 + bit l 12) :
    (k : ℝ) * b g + (c : ℝ) ≤ b 9 + b 10 + b 11 + b 12 := by
  obtain ⟨w, hw, hsum, heq⟩ := hd
  have hpoint (p : DirectedPath tail head 0 (dest i)) :
      (k : ℝ) * (p.flow g : ℝ) + (c : ℝ) ≤
      (p.flow 9 : ℝ) + (p.flow 10 : ℝ) + (p.flow 11 : ℝ) + (p.flow 12 : ℝ) := by
    have hh := hc p.arcs (table.complete p)
    simp only [bit_eq] at hh
    exact_mod_cast hh
  have hsum' := Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => mul_le_mul_of_nonneg_left (hpoint p) (hw p))
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum'
  have he (p : DirectedPath tail head 0 (dest i)) :
      w p * ((k : ℝ) * (p.flow g : ℝ)) = (k : ℝ) * (w p * (p.flow g : ℝ)) := by ring
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul] at hsum'
  simpa only [heq] using hsum'

/-- Every fractional feasible point on the small E1 graph saturates
every thin cap. Only the weak rows are assumed. -/
theorem thin_saturated {y : Fin 3 → Arc → ℝ}
    (hf : Feasible tail head 0 dest rules.T rules.M rules.lower y) :
    ∀ e, rules.T e → y 0 e + y 1 e + y 2 e = 1 := by
  have hd := fun i => (hf.unit_paths dag ne_source i).1
  obtain ⟨hmid, hgate⟩ := grid.force_first table (hd 0)
  rw [only_gate.1] at hgate
  norm_num at hgate
  have hle := table.load_le (hd 1) grid.second
  have hm := hf.mid 1 (by unfold Rules.M; decide +kernel)
  have hl := hf.lower 6
  rw [only_gate.1] at hl
  norm_num at hl
  have hb := four_cells (hd 1) 1 (-2) 2 (by decide +kernel)
  have hr := four_cells (hd 2) 6 2 0 (by decide +kernel)
  norm_num at hb hr
  have h9 := hf.thin 9 (by unfold Rules.T; decide +kernel)
  have h10 := hf.thin 10 (by unfold Rules.T; decide +kernel)
  have h11 := hf.thin 11 (by unfold Rules.T; decide +kernel)
  have h12 := hf.thin 12 (by unfold Rules.T; decide +kernel)
  have := (hf.unit 0).1 9
  have := (hf.unit 0).1 10
  have := (hf.unit 0).1 11
  have := (hf.unit 0).1 12
  intro e he
  have hcases : ∀ a, a ∈ rules.thin → a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 := by decide +kernel
  rcases hcases e he with rfl | rfl | rfl | rfl <;> linarith

end Small

namespace Origin

/-- Commodity loads coincide on the serial arcs, hence so do both
literal classes, the windows and the lower counts. -/
theorem serial {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest) :
    (∀ i, X.commodity i 0 = X.commodity i 1) ∧ X.aggregate 0 = X.aggregate 1 ∧
    (X.Thin 0 ↔ X.Thin 1) ∧ (X.Mid 0 ↔ X.Mid 1) ∧
    X.lowerWindow 0 = X.lowerWindow 1 ∧ X.upperWindow 0 = X.upperWindow 1 ∧
    X.undiscountedLower 0 = X.undiscountedLower 1 := by
  have hh : ∀ i, ∀ l ∈ tab (dest i), bit l 0 = bit l 1 := by decide +kernel
  have hx (i : Fin 3) : X.commodity i 0 = X.commodity i 1 := by
    have hd := X.pathDecomposition tail head i
    rw [hs, he] at hd
    obtain ⟨w, _, _, heq⟩ := hd
    rw [heq, heq]
    apply Finset.sum_congr rfl
    intro p _
    rw [← bit_eq, ← bit_eq, hh i _ (table.complete p)]
  have ha : X.aggregate 0 = X.aggregate 1 := Finset.sum_congr rfl (fun i _ => hx i)
  refine ⟨hx, ha, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [K3FractionalFlow.Thin, ha]
  · simp only [K3FractionalFlow.Mid, ha]
  · simp only [K3FractionalFlow.lowerWindow, K3FractionalFlow.normalized, hx]
  · simp only [K3FractionalFlow.upperWindow, K3FractionalFlow.normalized, hx]
  · simp only [K3FractionalFlow.undiscountedLower, K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.lowerWindow, K3FractionalFlow.normalized, hx]

/-- Separate incompatibility of the lower-two origin with a serial mid,
using just the mid lower bound and equality forced by the graph. -/
theorem serial_exclusion {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest) (hm : X.Mid 1) :
    X.undiscountedLower 0 ≤ 1 := by
  rw [(serial X hs he).2.2.2.2.2.2]
  exact X.undiscountedLower_le_one_of_mid (X.pathDecomposition tail head) 1 hm

end Origin

namespace Small

theorem unique_first : tab (dest 0) = [[0,1,2]] := by decide +kernel

theorem literal_mid_impossible {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest) :
    X.commodity 0 1 = I.d1 ∧ I.d1 ≤ X.aggregate 1 ∧ ¬ X.Mid 1 :=
  grid.no_literal_mid table X hs he

theorem weak_mid_gate {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest)
    (hweak : X.normalized 0 1 + X.normalized 1 1 ≤ 1) :
    X.commodity 0 6 = 0 ∧ X.commodity 1 6 = 0 ∧
      X.aggregate 6 ≤ I.d3 ∧ X.undiscountedLower 6 = 0 :=
  grid.no_literal_gate table only_gate.1 X hs he hweak

end Small

namespace Wide

theorem unique_first : tab (dest 0) = [[0,1,2]] := by decide +kernel

theorem literal_mid_impossible {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest) :
    X.commodity 0 1 = I.d1 ∧ I.d1 ≤ X.aggregate 1 ∧ ¬ X.Mid 1 :=
  grid.no_literal_mid table X hs he

theorem weak_mid_gate {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest)
    (hweak : X.normalized 0 1 + X.normalized 1 1 ≤ 1) :
    X.commodity 0 4 = 0 ∧ X.commodity 1 4 = 0 ∧
      X.aggregate 4 ≤ I.d3 ∧ X.undiscountedLower 4 = 0 :=
  grid.no_literal_gate table only_gate.1 X hs he hweak

end Wide

namespace Origin

theorem unique_first : tab (dest 0) = [[0,1,2]] := by decide +kernel

theorem literal_mid_impossible {I : K3Instance tail head} (X : K3FractionalFlow tail head I)
    (hs : I.source = 0) (he : I.terminal = dest) :
    X.commodity 0 1 = I.d1 ∧ I.d1 ≤ X.aggregate 1 ∧ ¬ X.Mid 1 :=
  grid.no_literal_mid table X hs he

end Origin

end Msverify.K3.Q2.Crossing
