/-
Exact real-flow windows and actual path witnesses on the side-exit graph.
The finite count is taken over all routings of this graph.
-/
import Msverify.K3.Q2.Crossing.LiteralObstructions
import Msverify.K3.Q2.Crossing.Side

namespace Msverify.K3.Q2.Crossing.Side

open JointFractional

noncomputable def instanceOf (d : ℝ) (h : 8 ≤ d) : K3Instance tail head where
  source := 0
  terminal := dest
  demand := ![d, 8, 5]
  dag := dag
  terminal_ne_source := ne_source
  demand_pos := by
    intro i
    fin_cases i <;> norm_num; linarith
  demand_order₁₂ := h
  demand_order₂₃ := by change (5 : ℝ) ≤ 8; norm_num

private theorem scaled_of_listed {K : K3Instance tail head} {w : Fin 3 → Mixture Arc}
    (hs : K.source = 0) (he : K.terminal = dest)
    (hl : ∀ i, ∀ z ∈ w i, 0 < z.1 ∧ z.2 ∈ tab (dest i))
    (hd : ∀ i, (weight (w i) : ℝ) / 2 = K.demand i) (i : Fin 3) :
    RealSTFlow tail head K.source (K.terminal i) (K.demand i) (point 2 w i) := by
  have hf := table.scaled_flow (i := i) (w := w i) (fun z hz => (hl i z hz).2) 2
  rw [hs, he, ← hd i]
  simpa [point] using hf

noncomputable def K := instanceOf 9 (by norm_num)

theorem multipliers : K.m = 1 ∧ K.q = 1 ∧ K.OpenRegime := by
  have hm : K.m = 1 := by
    rw [K3Instance.m, Int.floor_eq_iff]
    change (↑(1 : ℤ) : ℝ) ≤ 8 / 5 ∧ (8 : ℝ) / 5 < ↑(1 : ℤ) + 1
    norm_num
  have hc : K.e2 = 5 := by rw [K3Instance.e2, hm]; norm_num; rfl
  refine ⟨hm, ?_, ?_⟩
  · rw [K3Instance.q, hc, Int.floor_eq_iff]
    change (↑(1 : ℤ) : ℝ) ≤ 9 / 5 ∧ (9 : ℝ) / 5 < ↑(1 : ℤ) + 1
    norm_num
  · rw [K3Instance.OpenRegime, K3Instance.rho2, hc]
    change 0 < (8 : ℝ) - 5
    norm_num

private theorem units (i : Fin 3) :
    RealSTFlow tail head K.source (K.terminal i) (K.demand i) (point 2 paths i) := by
  apply scaled_of_listed rfl rfl
  · decide +kernel
  · have hw : ∀ j, weight (paths j) = ![18,16,10] j := by decide +kernel
    intro j
    rw [hw]
    fin_cases j <;> norm_num [K, instanceOf]

noncomputable def X : K3FractionalFlow tail head K where
  commodity := point 2 paths
  nonneg i := (units i).1
  divergence i := (units i).2

theorem total_eq (e : Arc) : X.aggregate e = (total paths e : ℝ) / 2 := by
  rw [K3FractionalFlow.aggregate, Fin.sum_univ_three]
  simpa [X] using point_total 2 paths e

/-- Twice every original aggregate arc load, in arc-index order. -/
theorem original_totals (e : Arc) :
    X.aggregate e = ((![30,14,2,14,7,7,6,6,13,13,13,13,7,6,5,8,8,8,5,5,16]
      : Arc → ℤ) e : ℝ) / 2 := by
  have hh : ∀ a : Arc, total paths a =
      ![30,14,2,14,7,7,6,6,13,13,13,13,7,6,5,8,8,8,5,5,16] a := by decide +kernel
  rw [total_eq, hh]

theorem positive (e : Arc) : 0 < X.aggregate e := by
  have h : ∀ a, 0 < total paths a := by decide +kernel
  rw [total_eq]
  exact div_pos (by exact_mod_cast h e) (by norm_num)

theorem classes (e : Arc) : (X.Thin e ↔ rules.T e) ∧ (X.Mid e ↔ rules.M e) := by
  have ht : ∀ a, total paths a < 10 ↔ a ∈ rules.thin := by decide +kernel
  have hm : ∀ a, 10 ≤ total paths a ∧ total paths a < 16 ↔ a ∈ rules.mid := by decide +kernel
  rw [K3FractionalFlow.Thin, K3FractionalFlow.Mid, total_eq, Rules.T, Rules.M, ← ht e, ← hm e]
  change ((total paths e : ℝ) / 2 < 5 ↔ _) ∧ (5 ≤ (total paths e : ℝ) / 2 ∧
    (total paths e : ℝ) / 2 < 8 ↔ _)
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
  norm_num
  norm_cast

/-- Integer numerator for 144 times the rounded aggregate. -/
def roundedNum (e : Arc) : ℤ :=
  40 * mass (paths 0) e + 45 * mass (paths 1) e + 72 * mass (paths 2) e

/-- Integer numerator for 720 times the real number inside the ceiling. -/
def windowNum (e : Arc) : ℤ :=
  max 0 (max (roundedNum e) (72 * total paths e - 576) - 720)

theorem rounded_eq (e : Arc) : X.roundedAggregate e = (roundedNum e : ℝ) / 144 := by
  have he2 : K.e2 = 5 := by rw [K3Instance.e2, multipliers.1]; norm_num; rfl
  have he1 : K.e1 = 5 := by rw [K3Instance.e1, multipliers.2.1, he2]; norm_num
  rw [K3FractionalFlow.roundedAggregate, he1, he2]
  change 5 * ((mass (paths 0) e : ℝ) / 2 / 9) +
    5 * ((mass (paths 1) e : ℝ) / 2 / 8) + (mass (paths 2) e : ℝ) / 2 = _
  unfold roundedNum
  push_cast
  ring

theorem lower_formula (e : Arc) : X.undiscountedLower e = ⌈(windowNum e : ℝ) / 720⌉ := by
  have hc : K.c = 5 := by rw [K3Instance.c, K3Instance.e2, multipliers.1]; norm_num; rfl
  have hr : K.rho1 = 4 := by
    rw [K3Instance.rho1, K3Instance.e1, multipliers.2.1]
    change (9 : ℝ) - ↑(1 : ℤ) * K.c = 4
    rw [hc]
    norm_num
  rw [K3FractionalFlow.undiscountedLower, X.rounded_add_lower_eq_max_of_q_one multipliers.2.1,
    rounded_eq, total_eq, hr, hc]
  congr 1
  have h : (total paths e : ℝ) / 2 - 4 = (72 * (total paths e : ℝ) - 576) / 144 := by ring
  rw [h, max_div_div_right (by norm_num : (0 : ℝ) ≤ 144)]
  unfold windowNum
  push_cast
  generalize max (roundedNum e : ℝ) (72 * (total paths e : ℝ) - 576) = z
  by_cases hz : z ≤ 720
  · rw [max_eq_left (by linarith : z / 144 - 5 ≤ 0),
      max_eq_left (by linarith : z - 720 ≤ 0)]
    norm_num
  · rw [max_eq_right (by linarith : 0 ≤ z / 144 - 5),
      max_eq_right (by linarith : 0 ≤ z - 720)]
    ring

theorem lower_eq (e : Arc) : X.undiscountedLower e = rules.lower e := by
  have hn : ∀ a, (rules.lower a - 1) * 720 < windowNum a ∧ windowNum a ≤ rules.lower a * 720 :=
    by decide +kernel
  rw [lower_formula, Int.ceil_eq_iff, lt_div_iff₀ (by norm_num : (0 : ℝ) < 720),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 720)]
  exact_mod_cast hn e

theorem loads :
    X.aggregate 0 = 15 ∧ X.aggregate 1 = 7 ∧
      ∀ a, a ∈ ([8,9,10,11] : List Arc) → X.aggregate a = 13 / 2 ∧ X.Mid a := by
  have h : total paths 0 = 30 ∧ total paths 1 = 14 ∧
      ∀ a ∈ ([8,9,10,11] : List Arc), total paths a = 13 ∧ a ∈ rules.mid := by decide +kernel
  refine ⟨by rw [total_eq, h.1]; norm_num, by rw [total_eq, h.2.1]; norm_num, ?_⟩
  intro a ha
  exact ⟨by rw [total_eq, (h.2.2 a ha).1]; norm_num, (classes a).2.mpr (h.2.2 a ha).2⟩

theorem literal_iff (p : Routing tail head 0 dest) :
    (rules.test (encode p)).good = true ↔
      PathFeasible tail head 0 dest X.Thin X.Mid X.undiscountedLower p := by
  have hT : X.Thin = rules.T := funext (fun e => propext (classes e).1)
  have hM : X.Mid = rules.M := funext (fun e => propext (classes e).2)
  rw [hT, hM, funext lower_eq]
  exact Rules.good_iff covers p

def good : Triple Arc := ([0,20], [0,1,7,9,16], [3,4,8,13,10,18])

def bad : Triple Arc := ([0,1,2], [0,1,7,9,16], [3,4,8,13,10,18])

/-- The repaired triple also satisfies both arc-wise discrepancy bounds
for the unrounded demands on this particular instance. -/
theorem good_discrepancy (p : Routing tail head 0 dest) (he : encode p = good) :
    FinalGood tail head X p := by
  have hf : ∀ e, |2 * (9 * bit good.1 e + 8 * bit good.2.1 e + 5 * bit good.2.2 e) -
      total paths e| ≤ 18 := by decide +kernel
  intro e
  have hh := abs_le.mp (hf e)
  have hc : -(18 : ℝ) ≤ 2 * (9 * (bit good.1 e : ℝ) + 8 * (bit good.2.1 e : ℝ) +
      5 * (bit good.2.2 e : ℝ)) - (total paths e : ℝ) ∧
      2 * (9 * (bit good.1 e : ℝ) + 8 * (bit good.2.1 e : ℝ) +
      5 * (bit good.2.2 e : ℝ)) - (total paths e : ℝ) ≤ 18 := by exact_mod_cast hh
  rw [← he] at hc
  simp only [encode, bit_eq] at hc
  rw [routingLoad, Fin.sum_univ_three, total_eq, abs_le]
  change -(9 : ℝ) ≤ 9 * ((p 0).flow e : ℝ) + 8 * ((p 1).flow e : ℝ) +
      5 * ((p 2).flow e : ℝ) - (total paths e : ℝ) / 2 ∧
      9 * ((p 0).flow e : ℝ) + 8 * ((p 1).flow e : ℝ) +
      5 * ((p 2).flow e : ℝ) - (total paths e : ℝ) / 2 ≤ 9
  constructor <;> linarith

theorem repaired :
    ∃ p : Routing tail head 0 dest, encode p = good ∧
      PathFeasible tail head 0 dest X.Thin X.Mid X.undiscountedLower p ∧
      Foundation.CarrierPathFeasible X (p 2) (pathLoad p) ∧ FinalGood tail head X p := by
  obtain ⟨p, he⟩ := table.decode (l := good) (by decide +kernel)
  have hp := (literal_iff p).mp (by rw [he]; decide +kernel)
  exact ⟨p, he, hp, (carrierPath_iff_triple X multipliers.2.1 _ _).mpr
    ⟨p, rfl, rfl, hp⟩, good_discrepancy p he⟩

theorem negative_control :
    ∃ p : Routing tail head 0 dest, encode p = bad ∧ X.Mid 1 ∧
      (p 0).flow 1 + (p 1).flow 1 = 2 ∧
      ¬ PathFeasible tail head 0 dest X.Thin X.Mid X.undiscountedLower p := by
  obtain ⟨p, he⟩ := table.decode (l := bad) (by decide +kernel)
  have hm := (classes 1).2.mpr (by unfold Rules.M; decide +kernel)
  have hh : bit bad.1 1 + bit bad.2.1 1 = 2 := by decide +kernel
  rw [← he] at hh
  simp only [encode, bit_eq] at hh
  exact ⟨p, he, hm, hh, fun h => by have := h.mid 1 hm; omega⟩

/-- The two remaining commodities never enter the first terminal on
the guard arc. In the Q2 regime this forces its literal lower to vanish. -/
theorem guard_zero {I : K3Instance tail head} (Y : K3FractionalFlow tail head I)
    (hs : I.source = 0) (ht : I.terminal = dest) (hm : I.m = 1) (hq : I.q = 1) :
    Y.commodity 1 2 = 0 ∧ Y.commodity 2 2 = 0 ∧
    Y.commodity 0 2 ≤ I.d1 ∧ Y.undiscountedLower 2 = 0 := by
  have hz (i : Fin 3) (hi : i ≠ 0) : Y.commodity i 2 = 0 := by
    have hall : ∀ j, j ≠ 0 → ∀ l ∈ tab (dest j), bit l 2 = 0 := by decide +kernel
    have hd := Y.pathDecomposition tail head i
    rw [hs, ht] at hd
    simpa using table.constant_load hd 2 0 (hall i hi)
  have hy := hz 1 (by decide)
  have hr := hz 2 (by decide)
  refine ⟨hy, hr, (Y.pathDecomposition tail head 0).flow_le_value tail head 2, ?_⟩
  apply (LowLowerSlack.graph_lower_zero_iff_normalized_total_le_one Y hm hq 2).mpr
  have hb := Y.normalized_le_one (Y.pathDecomposition tail head) 0 2
  simpa [K3FractionalFlow.normalized, hy, hr] using hb

def inside : List Vertex := [0,1,2,3,4,5,6,7,9]

theorem cut_shape :
    outCut tail head inside.toFinset = {9, 10} ∧ inCut tail head inside.toFinset = ∅ ∧
      0 ∈ inside ∧ dest 0 ∈ inside ∧ dest 1 ∉ inside ∧ dest 2 ∉ inside := by
  have h : ∀ e, ((tail e ∈ inside ∧ head e ∉ inside) ↔ (e = 9 ∨ e = 10)) ∧
      (head e ∈ inside → tail e ∈ inside) := by decide +kernel
  refine ⟨?_, ?_, by decide +kernel⟩
  · ext e
    simpa [outCut] using (h e).1
  · ext e
    simp only [inCut, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      Finset.notMem_empty, iff_false]
    exact fun hh => hh.1 ((h e).2 hh.2)

theorem two_cell_cut {I : K3Instance tail head} (Y : K3FractionalFlow tail head I)
    (hs : I.source = 0) (ht : I.terminal = dest) :
    Y.aggregate 9 + Y.aggregate 10 = I.d2 + I.d3 ∧ ¬ (Y.Thin 9 ∧ Y.Thin 10) := by
  obtain ⟨hout, hin, h0, h1, h2, h3⟩ := cut_shape
  have he (i : Fin 3) : Y.commodity i 9 + Y.commodity i 10 =
      if i = 0 then 0 else I.demand i := by
    have hc := crossing_identity tail head (Y.commodity i) inside.toFinset
    simp_rw [Y.divergence] at hc
    rw [sum_realEndpointBalance, hout, hin, hs, ht] at hc
    have hn : (9 : Arc) ≠ 10 := by decide
    fin_cases i <;> simpa [h0, h1, h2, h3, hn] using hc.symm
  have hload : Y.aggregate 9 + Y.aggregate 10 = I.d2 + I.d3 := by
    have h1 := he 0
    have h2 := he 1
    have h3 := he 2
    simp only [K3FractionalFlow.aggregate, Fin.sum_univ_three, K3Instance.d2, K3Instance.d3]
    rw [if_neg (by decide : (2 : Fin 3) ≠ 0)] at h3
    norm_num at h1 h2
    linarith
  refine ⟨hload, ?_⟩
  rintro ⟨h9, h10⟩
  unfold K3FractionalFlow.Thin at h9 h10
  linarith [I.d3_le_d2]

theorem strict_cut {I : K3Instance tail head} (Y : K3FractionalFlow tail head I)
    (hs : I.source = 0) (ht : I.terminal = dest) (hm : I.m = 1) (ho : I.OpenRegime) :
    2 * I.c < Y.aggregate 9 + Y.aggregate 10 := by
  rw [(two_cell_cut Y hs ht).1, I.d2_eq_c_add_rho2, ← I.c_eq_d3_of_m_eq_one hm]
  unfold K3Instance.OpenRegime at ho
  linarith

/- The open-regime predicate alone does not force q = 1. -/
namespace Larger

noncomputable def J := instanceOf 11 (by norm_num)

def changed : Fin 3 → Mixture Arc := ![[(2,[0,20]), (20,[0,1,2])], paths 1, paths 2]

private theorem units (i : Fin 3) :
    RealSTFlow tail head J.source (J.terminal i) (J.demand i) (point 2 changed i) := by
  apply scaled_of_listed rfl rfl
  · decide +kernel
  · have hw : ∀ j, weight (changed j) = ![22,16,10] j := by decide +kernel
    intro j
    rw [hw]
    fin_cases j <;> norm_num [J, instanceOf]

noncomputable def Y : K3FractionalFlow tail head J where
  commodity := point 2 changed
  nonneg i := (units i).1
  divergence i := (units i).2

/-- The same graph with m = 1, q = 2 has a positive lower on the guard.
It remains in the literal open regime and uses every arc. -/
theorem guard_positive : J.OpenRegime ∧ J.m = 1 ∧ J.q = 2 ∧
    (∀ e, 0 < Y.aggregate e) ∧ Y.undiscountedLower 2 = 1 := by
  have hm : J.m = 1 := by
    rw [K3Instance.m, Int.floor_eq_iff]
    change (↑(1 : ℤ) : ℝ) ≤ 8 / 5 ∧ (8 : ℝ) / 5 < ↑(1 : ℤ) + 1
    norm_num
  have hc : J.e2 = 5 := by rw [K3Instance.e2, hm]; norm_num; rfl
  have hq : J.q = 2 := by
    rw [K3Instance.q, hc, Int.floor_eq_iff]
    change (↑(2 : ℤ) : ℝ) ≤ 11 / 5 ∧ (11 : ℝ) / 5 < ↑(2 : ℤ) + 1
    norm_num
  refine ⟨?_, hm, hq, ?_, ?_⟩
  · rw [K3Instance.OpenRegime, K3Instance.rho2, hc]
    change 0 < (8 : ℝ) - 5
    norm_num
  · intro e
    have hh : ∀ a, 0 < total changed a := by decide +kernel
    rw [K3FractionalFlow.aggregate, Fin.sum_univ_three]
    change 0 < point 2 changed 0 e + point 2 changed 1 e + point 2 changed 2 e
    rw [point_total]
    exact div_pos (by exact_mod_cast hh e) (by norm_num)
  · have hraw : ∀ i, mass (changed i) 2 = ![20,0,0] i := by decide +kernel
    have he : J.e1 = 10 := by rw [K3Instance.e1, hq, hc]; norm_num
    rw [K3FractionalFlow.undiscountedLower, Int.ceil_eq_iff]
    simp only [K3FractionalFlow.roundedAggregate, K3FractionalFlow.lowerWindow,
      K3FractionalFlow.normalized, K3Instance.rho1, K3Instance.rho2, K3Instance.c,
      he, hc, Y, point, scaled, hraw]
    rw [show (![20,0,0] : Fin 3 → ℤ) 2 = 0 by rfl]
    norm_num [J, instanceOf, K3Instance.d1, K3Instance.d2, max_def]

end Larger

end Msverify.K3.Q2.Crossing.Side
