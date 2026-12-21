/-
Finite real single-source flow decomposition from aggregate balance, without
any supplied route weights. See RealDecomposition.md for the argument.
-/
import Msverify.Foundations.FlowBasics
import Msverify.Shared.DAGPathExtraction

namespace Msverify

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
variable [DecidableEq V] [DecidableEq A]
variable (tail head : A → V)

omit [Fintype V] in
/-- Weighted paths give a real flow, with no acyclicity hypothesis. -/
theorem PathDecomposition.realSTFlow
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow) :
    RealSTFlow tail head s t value flow := by
  refine ⟨hdec.flow_nonneg tail head, ?_⟩
  obtain ⟨w, _, hsum, hload⟩ := hdec
  intro v
  have hflow := funext hload
  rw [hflow, div_fintype_sum tail head
    (fun (p : DirectedPath tail head s t) a => w p * (p.flow a : ℝ))]
  simp_rw [DirectedPath.real_div_smul]
  unfold realEndpointBalance
  rw [Finset.sum_sub_distrib]
  split_ifs <;> simp [hsum]

omit [Fintype V] in
/-- Aggregating the weighted paths recovers the simultaneous balance equations. -/
theorem fractionalMultiflow_of_pathDecomposition
    {s : V} {terminal : I → V} {demand : I → ℝ} {flow : A → ℝ}
    {commodity : I → A → ℝ}
    (hdec : ∀ i, PathDecomposition tail head s (terminal i) (demand i) (commodity i))
    (hsum : ∀ a, ∑ i, commodity i a = flow a) :
    FractionalMultiflow tail head s terminal demand flow := by
  rw [← funext hsum]
  exact realSTFlow_sum tail head (fun i => (hdec i).realSTFlow tail head)

namespace RealDecomposition

omit [DecidableEq A] in
/-- A cut at the rank of the arc tail excludes leftover circulation. -/
theorem zero_of_zero_div
    {flow : A → ℝ} (hdag : IsRankedDAG tail head)
    (hf : ∀ a, 0 ≤ flow a)
    (hdiv : ∀ v, div tail head flow v = 0) :
    ∀ a, flow a = 0 := by
  obtain ⟨rank, hrank⟩ := hdag
  intro a
  let S := Finset.univ.filter (fun v => rank v ≤ rank (tail a))
  have hin : inCut tail head S = ∅ := by
    ext b
    simp only [inCut, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    exact fun h => h.1 (le_trans (hrank b).le h.2)
  have ha : a ∈ outCut tail head S := by
    simp [outCut, S, hrank a]
  have hcut := crossing_identity tail head flow S
  simp [hin, hdiv] at hcut
  exact le_antisymm
    ((Finset.single_le_sum (f := flow) (fun b _ => hf b) ha).trans_eq hcut.symm)
    (hf a)

/-- Every positive demand admits a path in the positive support. A DAG is
unnecessary for this step. Only the support indicator is integer-valued. -/
theorem supported_path
    {s : V} {terminal : I → V} {demand : I → ℝ} {flow : A → ℝ}
    (hflow : FractionalMultiflow tail head s terminal demand flow)
    (hd : ∀ i, 0 ≤ demand i)
    (i : I) (hi : 0 < demand i) (hne : terminal i ≠ s) :
    ∃ p : DirectedPath tail head s (terminal i), ∀ a ∈ p.arcs, 0 < flow a := by
  classical
  let bit : A → ℤ := fun a => if 0 < flow a then 1 else 0
  have hbit (a : A) : 0 < bit a ↔ 0 < flow a := by
    by_cases ha : 0 < flow a <;> simp [bit, ha]
  let R := PositiveAdj tail head bit
  let S := Finset.univ.filter (Relation.ReflTransGen R s)
  have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hreach : Relation.ReflTransGen R s (terminal i) := by
    by_contra hn
    have hout : ∑ a ∈ outCut tail head S, flow a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have h := (Finset.mem_filter.mp ha).2
      refine le_antisymm (le_of_not_gt ?_) (hflow.1 a)
      intro hpos
      have hr : Relation.ReflTransGen R s (tail a) := (Finset.mem_filter.mp h.1).2
      exact h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hr.tail ⟨a, rfl, rfl, (hbit a).mpr hpos⟩⟩)
    have hcut : (∑ v ∈ S, div tail head flow v) ≤ 0 := by
      rw [crossing_identity, hout, zero_sub]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun a _ => hflow.1 a)
    have hsum : (∑ v ∈ S, div tail head flow v) =
        ∑ j, if terminal j ∈ S then 0 else demand j := by
      simp_rw [hflow.2, multiflowBalance]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold realEndpointBalance
      rw [Finset.sum_sub_distrib]
      by_cases ht : terminal j ∈ S <;> simp [hs, ht]
    have hti : terminal i ∉ S := fun h => hn (Finset.mem_filter.mp h).2
    rw [hsum] at hcut
    apply (not_lt.mpr hcut)
    apply (Finset.sum_pos_iff_of_nonneg (fun j _ => ?_)).mpr
    · exact ⟨i, Finset.mem_univ i, by simpa [hti] using hi⟩
    · split_ifs <;> simp [hd]
  obtain ⟨vertices, hnodup, hchain, hlast⟩ :=
    List.exists_nodup_isChain_cons_of_relationReflTransGen hreach
  have hneList : vertices ≠ [] := by
    intro h
    subst vertices
    simp at hlast
    exact hne hlast.symm
  obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hneList
  obtain ⟨arcs, hNonempty, hstart, hmap, harcs, hpos⟩ :=
    exists_arcList_of_positive_chain tail head (flow := bit) rest hchain
  have hend : (arcs.map head).getLast? = some (terminal i) := by
    rw [hmap]
    simpa using hlast
  rw [List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hNonempty] at hend
  let p : DirectedPath tail head s (terminal i) :=
    { arcs := arcs
      arcs_ne_nil := hNonempty
      arc_nodup := List.Nodup.of_map head (by rw [hmap]; exact hnodup.tail)
      start_eq := hstart
      end_eq := Option.some.inj hend
      chain := harcs
      vertex_nodup := by simpa [hmap] using hnodup }
  exact ⟨p, fun a ha => (hbit a).mp (hpos a ha)⟩

private noncomputable def positive {α : Type*} [Fintype α] (x : α → ℝ) : Finset α :=
  Finset.univ.filter (fun a => 0 < x a)

private theorem support_subset {α : Type*} [Fintype α] {x y : α → ℝ}
    (h : ∀ a, y a ≤ x a) : positive y ⊆ positive x := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (h a)⟩

private theorem card_drop {α : Type*} [Fintype α] {x y : α → ℝ}
    (h : positive y ⊆ positive x) {a : α}
    (hx : 0 < x a) (hy : y a = 0) :
    (positive y).card < (positive x).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset h]
  exact ⟨a, by simp [positive, hx], by simp [positive, hy]⟩

omit [Fintype V] [DecidableEq V] in
/-- Adding a multiple of one path to a decomposed commodity. -/
theorem add_path
    {s t : V} {value z : ℝ} {flow : A → ℝ}
    (hdec : PathDecomposition tail head s t value flow)
    (p : DirectedPath tail head s t) (hz : 0 ≤ z) :
    PathDecomposition tail head s t (value + z)
      (fun a => flow a + z * (p.flow a : ℝ)) := by
  classical
  obtain ⟨w, hw, hsum, hload⟩ := hdec
  refine ⟨fun q => w q + if q = p then z else 0, ?_, ?_, ?_⟩
  · intro q
    exact add_nonneg (hw q) (by split_ifs <;> simp [hz])
  · simp [Finset.sum_add_distrib, hsum]
  · intro a
    simp [add_mul, ite_mul, Finset.sum_add_distrib, hload a]

omit [Fintype V] in
/-- Remove a positive amount along a supported path. The amount is limited
by the selected demand **and** the bottleneck arc. This makes the measure
drop even when the selected terminal also forwards flow to another one. -/
private theorem peel
    {s : V} {terminal : I → V} {demand : I → ℝ} {flow : A → ℝ}
    (hflow : FractionalMultiflow tail head s terminal demand flow)
    (hd : ∀ i, 0 ≤ demand i)
    (i : I) (hi : 0 < demand i) (p : DirectedPath tail head s (terminal i))
    (hsupp : ∀ a ∈ p.arcs, 0 < flow a) [DecidableEq I] :
    ∃ z : ℝ, 0 < z ∧
      let d' : I → ℝ := fun j => demand j - if j = i then z else 0
      let f' : A → ℝ := fun a => flow a - z * (p.flow a : ℝ)
      (∀ j, 0 ≤ d' j) ∧ FractionalMultiflow tail head s terminal d' f' ∧
        (positive d').card + (positive f').card <
          (positive demand).card + (positive flow).card := by
  classical
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image p.arcs.toFinset flow
      ((List.toFinset_nonempty_iff _).mpr p.arcs_ne_nil)
  have hbmem := List.mem_toFinset.mp hb
  have hbpos := hsupp b hbmem
  let z := min (demand i) (flow b)
  have hz : 0 < z := lt_min hi hbpos
  refine ⟨z, hz, ?_⟩
  intro d' f'
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simp [d', z]
    · simpa [d', hji] using hd j
  · intro a
    rcases p.flow_eq_zero_or_one a with ha | ha
    · simpa [f', ha] using hflow.1 a
    · have hza : z ≤ flow a :=
        (min_le_right _ _).trans (hmin a
          (List.mem_toFinset.mpr ((p.flow_eq_one_iff_mem a).mp ha)))
      simpa [f', ha] using sub_nonneg.mpr hza
  · intro v
    have hdiff :
        div tail head f' v = div tail head flow v -
          div tail head (fun a => z * (p.flow a : ℝ)) v := by
      unfold f' div
      simp_rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff, hflow.2, p.real_div_smul]
    unfold multiflowBalance
    calc
      _ = ∑ j, (realEndpointBalance s (terminal j) (demand j) v -
                  if j = i then realEndpointBalance s (terminal i) z v else 0) := by
          simp [Finset.sum_sub_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp only [d', realEndpointBalance, ↓reduceIte]
          split_ifs <;> ring
        · simp [d', hji]
  · have hds : positive d' ⊆ positive demand := by
      apply support_subset
      intro j
      exact sub_le_self _ (by split_ifs <;> simp [hz.le])
    have hfs : positive f' ⊆ positive flow := by
      apply support_subset
      intro a
      exact sub_le_self _ (mul_nonneg hz.le (by exact_mod_cast p.flow_nonneg a))
    rcases le_total (demand i) (flow b) with h | h
    · have hi' : d' i = 0 := by simp [d', z, min_eq_left h]
      exact Nat.add_lt_add_of_lt_of_le (card_drop hds hi hi') (Finset.card_le_card hfs)
    · have hbflow := (p.flow_eq_one_iff_mem b).mpr hbmem
      have hb' : f' b = 0 := by simp [f', hbflow, z, min_eq_right h]
      exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card hds) (card_drop hfs hbpos hb')

end RealDecomposition

open RealDecomposition

/-- Decompose the given aggregate real flow into one flow per demand and
each of those flows into actual directed paths. The terminal map may repeat
destinations, but the source is excluded because paths are nonempty. -/
theorem FractionalMultiflow.exists_pathDecomposition
    {s : V} {terminal : I → V} {demand : I → ℝ} {flow : A → ℝ}
    (hflow : FractionalMultiflow tail head s terminal demand flow)
    (hdag : IsRankedDAG tail head)
    (hterm : ∀ i, terminal i ≠ s)
    (hd : ∀ i, 0 ≤ demand i) :
    ∃ commodity : I → A → ℝ,
      (∀ i, PathDecomposition tail head s (terminal i) (demand i) (commodity i)) ∧
      (∀ a, ∑ i, commodity i a = flow a) := by
  classical
  generalize hsize : (positive demand).card + (positive flow).card = n
  induction n using Nat.strong_induction_on generalizing demand flow with
  | h n ih =>
    by_cases hex : ∃ i, 0 < demand i
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨p, hsupp⟩ := supported_path tail head hflow hd i hi (hterm i)
      obtain ⟨z, hz, hres⟩ := peel tail head hflow hd i hi p hsupp
      let d' : I → ℝ := fun j => demand j - if j = i then z else 0
      let f' : A → ℝ := fun a => flow a - z * (p.flow a : ℝ)
      have hlt : (positive d').card + (positive f').card < n := by
        rw [← hsize]
        exact hres.2.2
      obtain ⟨g, hdec, haggr⟩ := ih _ hlt hres.2.1 hres.1 rfl
      refine ⟨fun j a => g j a + if j = i then z * (p.flow a : ℝ) else 0, ?_, ?_⟩
      · intro j
        by_cases hji : j = i
        · subst j
          simpa [d'] using add_path tail head (hdec i) p hz.le
        · simpa [d', hji] using hdec j
      · intro a
        simp [Finset.sum_add_distrib, haggr a]
    · have hd0 : ∀ i, demand i = 0 :=
        fun i => le_antisymm (le_of_not_gt (fun hi => hex ⟨i, hi⟩)) (hd i)
      have hf0 := zero_of_zero_div tail head hdag hflow.1
        (fun v => by rw [hflow.2]; simp [multiflowBalance, realEndpointBalance, hd0])
      refine ⟨fun _ _ => 0, ?_, ?_⟩
      · intro i
        exact ⟨fun _ => 0, fun _ => le_rfl, by simp [hd0], fun a => by simp⟩
      · intro a
        simp [hf0]

/-- F02 at real values, including zero and the case of an unreachable sink. -/
theorem RealSTFlow.pathDecomposition
    {s t : V} {value : ℝ} {flow : A → ℝ}
    (hflow : RealSTFlow tail head s t value flow)
    (hdag : IsRankedDAG tail head) (hne : t ≠ s) (hvalue : 0 ≤ value) :
    PathDecomposition tail head s t value flow := by
  have hm : FractionalMultiflow tail head s (fun _ : Unit => t) (fun _ => value) flow := by
    refine ⟨hflow.1, ?_⟩
    intro v
    simpa [multiflowBalance] using hflow.2 v
  obtain ⟨g, hdec, haggr⟩ := hm.exists_pathDecomposition tail head hdag
    (fun _ => hne) (fun _ => hvalue)
  have heq : g () = flow := by
    funext a
    simpa using haggr a
  rw [← heq]
  exact hdec ()

end Msverify
