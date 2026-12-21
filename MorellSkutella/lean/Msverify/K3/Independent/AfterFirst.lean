/- Exploratory strengthening of PoolLength with the first arc removed.
Only the crossing counts change. The shift and both boxes use the full path. -/
import Msverify.K3.Independent.PoolLength

namespace Msverify.K3.Pooled.AfterFirst

open Finset Omit RedPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ}
  {q : DirectedPath tail head s f} {a : A}

private theorem limits {z : ℝ} {j : ℤ} (r : Bool) (hb : 0 < b) (hu : b < D)
    (_hz : 0 ≤ z) (hj : j = 0 ∨ j = 1) (hs : j = 1 → 0 < z) :
    0 ≤ lo D b z j r ∧ lo D b z j r ≤ hi D b z j r ∧
      (r = true → j ≤ lo D b z j r) ∧ (0 < hi D b z j r → 0 < z) := by
  unfold lo hi
  grind

open scoped Classical in
private theorem entry {z : ℝ} {j : ℤ} (r : Bool) (hb : 0 < b) (hu : b < D)
    (hz : 0 ≤ z) (hj : j = 0 ∨ j = 1) :
    (lo D b z j r : ℝ)*D - (z + (D-b)*j) ≤
      if j = 1 ∧ ¬hot D b z then (if r then b else -(D-b)) else 0 := by
  unfold lo hot
  rcases hj with rfl|rfl <;> cases r <;> norm_num <;>
    split_ifs <;> norm_num <;> grind

open scoped Classical in
private theorem leave {z : ℝ} {j : ℤ} (r : Bool) (hb : 0 < b) (hu : b < D)
    (_hz : 0 ≤ z) (hm : z ≤ 2*D+b) (hj : j = 0 ∨ j = 1) (hs : j = 1 → 0 < z) :
    z + (D-b)*j - (hi D b z j r : ℝ)*D ≤
      if j = 1 ∧ hot D b z then (if r then -b else D-b) else 0 := by
  unfold hi hot
  rcases hj with rfl|rfl <;> cases r <;> norm_num <;>
    split_ifs <;> norm_num <;> grind


open scoped Classical

noncomputable def act (a : A) (x : A → ℝ) (D b : ℝ) (q : DirectedPath tail head s f) :=
  (q.arcs.toFinset.erase a).filter fun e => hot D b (x e)

noncomputable def rest (a : A) (x : A → ℝ) (D b : ℝ) (q : DirectedPath tail head s f) :=
  (q.arcs.toFinset.erase a).filter fun e => ¬hot D b (x e)

theorem obstruction (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hz : D ≤ x a) (hj : q.flow a = 1)
    (hq : Covers x (D+b) q)
    (bad : ∀ N, ¬BluePrefix.Realizes tail head s u f x D b N) (r : Bool) :
    ∃ S : Finset V, b <
      (inCut tail head S ∩ rest a x D b q).card * (if r then b else -(D-b)) +
      (outCut tail head S ∩ act a x D b q).card * (if r then -b else D-b) := by
  let L (e) := lo D b (x e) (q.flow e) r
  let U (e) := hi D b (x e) (q.flow e) r
  have hl (e) : (L e : ℝ)*D-shift x D b q e ≤
      if e ∈ rest a x D b q then (if r then b else -(D-b)) else 0 := by
    by_cases he : e = a
    · subst e
      have bp := h.bp
      have bu := h.bu
      simp [rest,L,shift,hj,lo]
      split_ifs <;> grind
    simpa only [L,shift,rest,mem_filter,mem_erase,he,ne_eq,not_false_eq_true,true_and,
      List.mem_toFinset,← q.flow_eq_one_iff_mem]
      using entry r h.bp h.bu (h.nn e) (q.flow_eq_zero_or_one e)
  have hu' (e) : shift x D b q e - (U e : ℝ)*D ≤
      if e ∈ act a x D b q then (if r then -b else D-b) else 0 := by
    by_cases he : e = a
    · subst e
      have bp := h.bp
      have bu := h.bu
      have hm := h.max a
      simp [act,U,shift,hj,hi]
      split_ifs <;> grind
    simpa only [U,shift,act,mem_filter,mem_erase,he,ne_eq,not_false_eq_true,true_and,
      List.mem_toFinset,← q.flow_eq_one_iff_mem]
      using leave r h.bp h.bu (h.nn e) (h.max e) (q.flow_eq_zero_or_one e) (hq.1 e)
  by_contra! hn
  have hc (S : Finset V) : ∑ v ∈ S, B s u f v ≤
      (∑ e ∈ outCut tail head S, U e) - ∑ e ∈ inCut tail head S, L e := by
    have hi := sum_le_sum (s := inCut tail head S) fun e _ => hl e
    have ho := sum_le_sum (s := outCut tail head S) fun e _ => hu' e
    rw [sum_sub_distrib,← sum_mul,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at hi ho
    apply Int.lt_add_one_iff.mp
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    apply (mul_lt_mul_iff_left₀ (h.bp.trans h.bu)).mp
    have hg' := (add_le_add hi ho).trans (hn S)
    have gap := h.gap q S
    rw [Int.cast_sum] at gap
    linarith only [hg', gap]
  have hb : ∑ v, B s u f v = 0 := by simp [B,sum_add_distrib,sum_endpointBalance]
  have hl' (e) : L e ≤ U e :=
    (limits r h.bp h.bu (h.nn e) (q.flow_eq_zero_or_one e) (hq.1 e)).2.1
  obtain ⟨N,hN,hd⟩ := boundedTransshipment_of_cut tail head hl' hb hc
  exact bad N (h.box hg hu hf hq r N hN hd)


omit [Fintype V] in
theorem balance (q : DirectedPath tail head s f) (ha : tail a = s) (hj : q.flow a = 1) (x : A → ℝ) (D b : ℝ) (S : Finset V) :
    2*(outCut tail head S ∩ act a x D b q).card ≤
      (act a x D b q).card + 1 + 2*(inCut tail head S ∩ rest a x D b q).card ∧
    2*(inCut tail head S ∩ rest a x D b q).card ≤
      (rest a x D b q).card + 1 + 2*(outCut tail head S ∩ act a x D b q).card := by
  let y (e : A) : ℤ := q.flow e - if e = a then 1 else 0
  have divy (v) : div tail head y v = endpointBalance (head a) f 1 v := by
    have hd : div tail head y v = div tail head q.flow v -
        endpointBalance (tail a) (head a) 1 v := by
      simp only [div,y,sum_sub_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,endpointBalance]
      simp only [eq_comm]
      ring
    rw [hd,ha,q.div_flow]
    unfold endpointBalance
    ring
  have he (T : Finset A) : ∑ e ∈ T, y e =
      ((T ∩ act a x D b q).card : ℤ) + (T ∩ rest a x D b q).card := by
    have ht : T ∩ q.arcs.toFinset.erase a =
        (T ∩ act a x D b q) ∪ (T ∩ rest a x D b q) := by
      ext a
      simp only [mem_union,mem_inter,act,rest,mem_filter]
      tauto
    have hd : Disjoint (T ∩ act a x D b q) (T ∩ rest a x D b q) :=
      disjoint_left.mpr fun _ ha hb => (mem_filter.mp (mem_inter.mp hb).2).2
        (mem_filter.mp (mem_inter.mp ha).2).2
    rw [← Nat.cast_add,← card_union_of_disjoint hd,← ht,← nsmul_one,
      ← sum_const,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e = a
    · simp [he,y,hj]
    rcases q.flow_eq_zero_or_one e with h|h <;>
      simp [mem_erase,he,y,List.mem_toFinset,← q.flow_eq_one_iff_mem,h]
  have hd (T : Finset A) :
      (outCut tail head S ∩ T).card + (inCut tail head S ∩ T).card ≤ T.card := by
    have hd : Disjoint (outCut tail head S ∩ T) (inCut tail head S ∩ T) :=
      disjoint_left.mpr fun _ ha hb =>
        (mem_filter.mp (mem_inter.mp hb).1).2.1 (mem_filter.mp (mem_inter.mp ha).1).2.1
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have eq := crossing_identity tail head y S
  simp_rw [divy] at eq
  rw [sum_endpointBalance,he,he] at eq
  have := hd (act a x D b q)
  have := hd (rest a x D b q)
  split_ifs at eq <;> omega

/-- Every covering path to the pool is long if supported routing fails. -/
theorem length (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (ha : tail a = s) (hz : D ≤ x a) (hj : q.flow a = 1)
    (hq : Covers x (D+b) q)
    (bad : ∀ N, ¬BluePrefix.Realizes tail head s u f x D b N) :
    ∃ m : ℕ, D < m * (D-b) ∧ 2*m+1 ≤ q.arcs.length ∧
      2*m ≤ (act a x D b q).card + 3 ∧ 3 ≤ (rest a x D b q).card := by
  obtain ⟨S,hs⟩ := obstruction h hg hu hf hz hj hq bad false
  obtain ⟨T,ht⟩ := obstruction h hg hu hf hz hj hq bad true
  simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
  let i := (inCut tail head S ∩ rest a x D b q).card
  let o := (outCut tail head S ∩ act a x D b q).card
  have hio : i ≤ o := by
    by_contra! hn
    have hh : (o : ℝ) ≤ (i : ℝ) := by exact_mod_cast hn.le
    have hl := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.bu.le)
    unfold o i at hl
    linarith [h.bp]
  have hT : (outCut tail head T ∩ act a x D b q).card + 1 <
      (inCut tail head T ∩ rest a x D b q).card := by
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_one]
    apply (mul_lt_mul_iff_left₀ h.bp).mp
    linarith
  have hbnd := (balance q ha hj x D b S).1
  have hd := (balance q ha hj x D b T).2
  have he : (act a x D b q).card + (rest a x D b q).card = q.arcs.length-1 := by
    have hm : a ∈ q.arcs.toFinset := List.mem_toFinset.mpr ((q.flow_eq_one_iff_mem _).mp hj)
    rw [act,rest,card_filter_add_card_filter_not,card_erase_of_mem hm,
      List.toFinset_card_of_nodup q.arc_nodup]
  refine ⟨o-i+1,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hio]
    unfold o i
    linarith
  unfold o i
  omega

end Msverify.K3.Pooled.AfterFirst
