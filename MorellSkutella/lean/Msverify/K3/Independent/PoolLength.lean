/- Local tests for a light path to a pool of usable exits. -/
import Msverify.K3.Independent.BluePrefix

namespace Msverify.K3.Pooled

open Finset Omit RedPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ}
  {q : DirectedPath tail head s f}

def hot (D b z : ℝ) : Prop := b < z ∧ z < D ∨ D+b < z ∧ z < 2*D

noncomputable def lo (D b z : ℝ) (j : ℤ) (r : Bool) : ℤ :=
  if 2*D ≤ z ∨ (D+b < z ∧ j = 1) then 2 else
  if D < z ∨ (r = true ∧ j = 1) then 1 else 0

noncomputable def hi (D b z : ℝ) (j : ℤ) (r : Bool) : ℤ :=
  if z ≤ 0 then 0 else
  if z < D ∧ (r = false ∨ j = 0 ∨ z ≤ b) then 1 else
  if z ≤ D+b then 2 else 3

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


private theorem labels {z : ℝ} {j : ℤ} {r : Bool} {h l : ℝ}
    (hb : 0 < b) (hu : b < D) (hz : 0 ≤ z) (hm : z ≤ 2*D+b)
    (hj : j = 0 ∨ j = 1) (hh : h = 0 ∨ h = 1 ∨ h = 2) (hl : l = 0 ∨ l = 1)
    (hc : l = 1 → D+b < z → j = 1) (hf : r = true → l = (j : ℝ))
    (hlo : (lo D b z j r : ℝ) ≤ h+l) (hhi : h+l ≤ (hi D b z j r : ℝ)) :
    |D*h + b*l-z| ≤ D := by
  rw [abs_le]
  rcases hh with rfl|rfl|rfl <;> rcases hl with rfl|rfl <;>
    rcases hj with rfl|rfl <;> norm_num [lo,hi] at * <;> grind

structure Data (tail head : A → V) (s u f : V) (x : A → ℝ) (D b : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  max : ∀ e, x e ≤ 2*D+b
  bp : 0 < b
  bu : b < D
  cut : ∀ S : Finset V, ∃ m : ℝ, 0 ≤ m ∧ m ≤ D ∧
    (f ∉ S → m < D-b) ∧ (u ∉ S → m < D) ∧
    ∑ v ∈ S, div tail head x v =
      (if s ∈ S then 2*D+b else 0) - (if u ∈ S then D+b else 0) - m

theorem Data.guide (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hf : f ≠ s) :
    ∃ q : DirectedPath tail head s f, Covers x (D+b) q := by
  refine BluePrefix.Input.thread (u := u) (a := D-b) ?_ hg hf
  refine ⟨h.nn,h.bp,sub_nonneg.mpr h.bu.le,le_rfl,fun S => ?_⟩
  obtain ⟨m,h0,h1,h2,h3,hm⟩ := h.cut S
  exact ⟨m,h0,h1,fun hn => by linarith [h2 hn,h.bp],fun hn _ => by linarith [h3 hn],hm⟩


theorem Data.box (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Covers x (D+b) q) (r : Bool) (N : A → ℤ)
    (hN : ∀ e, lo D b (x e) (q.flow e) r ≤ N e ∧ N e ≤ hi D b (x e) (q.flow e) r)
    (hd : ∀ v, div tail head N v = B s u f v) :
    BluePrefix.Realizes tail head s u f x D b N := by
  have lm (e) := limits r h.bp h.bu (h.nn e) (q.flow_eq_zero_or_one e) (hq.1 e)
  have nn (e) : 0 ≤ N e := (lm e).1.trans (hN e).1
  have hs (e) (hn : 0 < N e) : 0 < x e := (lm e).2.2.2 (hn.trans_le (hN e).2)
  have decomp : ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      (r = true → R = q) ∧ ∀ e, N e = P.flow e + Q.flow e + R.flow e := by
    cases r
    · obtain ⟨P,Q,R,he⟩ := split_count hg hu hf nn hd
      exact ⟨P,Q,R,by simp,fun e => (he e).1⟩
    have hp : ∀ e ∈ q.arcs, 0 < N e := by
      intro e he
      have := ((lm e).2.2.1 rfl).trans (hN e).1
      rw [(q.flow_eq_one_iff_mem e).mpr he] at this
      omega
    obtain ⟨P,Q,he⟩ := Q2.JointFractional.two_paths tail head hg hu hu
      (subtractPath_nonneg tail head nn q hp) (by
        intro v
        rw [div_subtractPath,hd,B]
        ring)
    exact ⟨P,Q,q,fun _ => rfl,fun e => by rw [he,subtractPath]; omega⟩
  obtain ⟨P,Q,R,hr,he⟩ := decomp
  have hR : Supported x R := by
    intro e h1
    apply hs
    rw [he,h1]
    have := P.flow_nonneg e
    have := Q.flow_nonneg e
    omega
  refine ⟨P,Q,R,?_,?_,hR,fun e => ⟨he e,?_⟩⟩
  · intro e h1
    apply hs
    rw [he,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  · intro e h1
    apply hs
    rw [he,h1]
    have := P.flow_nonneg e
    have := R.flow_nonneg e
    omega
  rw [← mul_add]
  apply labels (r := r) h.bp h.bu (h.nn e) (h.max e) (q.flow_eq_zero_or_one e)
  · rcases P.flow_eq_zero_or_one e with hp|hp <;>
      rcases Q.flow_eq_zero_or_one e with hq|hq <;> norm_num [hp,hq]
  · exact_mod_cast R.flow_eq_zero_or_one e
  · intro h1 hz
    exact hq.2 R hR e (by exact_mod_cast h1) hz.le
  · intro ht
    rw [hr ht]
  · exact_mod_cast (hN e).1.trans (he e).le
  · exact_mod_cast (he e).ge.trans (hN e).2


noncomputable def shift (x : A → ℝ) (D b : ℝ) (q : DirectedPath tail head s f)
    (e : A) := x e + (D-b)*(q.flow e : ℝ)

theorem Data.gap (h : Data tail head s u f x D b) (q : DirectedPath tail head s f)
    (S : Finset V) :
    (∑ v ∈ S, B s u f v : ℤ)*D <
      (∑ e ∈ outCut tail head S, shift x D b q e) -
        (∑ e ∈ inCut tail head S, shift x D b q e) + (D-b) := by
  obtain ⟨m,hm,hD,hf,hu,he⟩ := h.cut S
  have hd (v) : div tail head (shift x D b q) v =
      div tail head x v + realEndpointBalance s f (D-b) v := by
    rw [← q.real_div_smul tail head]
    simp only [div,shift,sum_add_distrib]
    ring
  rw [← crossing_identity]
  simp only [hd,B,sum_add_distrib,sum_endpointBalance,he]
  rw [sum_realEndpointBalance]
  by_cases hf' : f ∈ S
  · by_cases hu' : u ∈ S
    · split_ifs <;> push_cast <;> linarith [h.bu]
    · split_ifs <;> push_cast <;> linarith [hu hu']
  split_ifs <;> push_cast <;> linarith [hf hf',h.bu]

open scoped Classical

noncomputable def active (x : A → ℝ) (D b : ℝ) (q : DirectedPath tail head s f) :=
  q.arcs.toFinset.filter fun e => hot D b (x e)

noncomputable def spare (x : A → ℝ) (D b : ℝ) (q : DirectedPath tail head s f) :=
  q.arcs.toFinset.filter fun e => ¬hot D b (x e)

theorem Data.obstruction (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Covers x (D+b) q)
    (bad : ∀ N, ¬BluePrefix.Realizes tail head s u f x D b N) (r : Bool) :
    ∃ S : Finset V, b <
      (inCut tail head S ∩ spare x D b q).card * (if r then b else -(D-b)) +
      (outCut tail head S ∩ active x D b q).card * (if r then -b else D-b) := by
  let L (e) := lo D b (x e) (q.flow e) r
  let U (e) := hi D b (x e) (q.flow e) r
  have hl (e) : (L e : ℝ)*D-shift x D b q e ≤
      if e ∈ spare x D b q then (if r then b else -(D-b)) else 0 := by
    simpa only [L,shift,spare,mem_filter,List.mem_toFinset,← q.flow_eq_one_iff_mem]
      using entry r h.bp h.bu (h.nn e) (q.flow_eq_zero_or_one e)
  have hu' (e) : shift x D b q e - (U e : ℝ)*D ≤
      if e ∈ active x D b q then (if r then -b else D-b) else 0 := by
    simpa only [U,shift,active,mem_filter,List.mem_toFinset,← q.flow_eq_one_iff_mem]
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
theorem balance (q : DirectedPath tail head s f) (x : A → ℝ) (D b : ℝ) (S : Finset V) :
    2*(outCut tail head S ∩ active x D b q).card ≤
      (active x D b q).card + 1 + 2*(inCut tail head S ∩ spare x D b q).card ∧
    2*(inCut tail head S ∩ spare x D b q).card ≤
      (spare x D b q).card + 1 + 2*(outCut tail head S ∩ active x D b q).card := by
  have he (T : Finset A) : ∑ a ∈ T, q.flow a =
      ((T ∩ active x D b q).card : ℤ) + (T ∩ spare x D b q).card := by
    have ht : T ∩ q.arcs.toFinset =
        (T ∩ active x D b q) ∪ (T ∩ spare x D b q) := by
      ext a
      simp only [mem_union,mem_inter,active,spare,mem_filter]
      tauto
    have hd : Disjoint (T ∩ active x D b q) (T ∩ spare x D b q) :=
      disjoint_left.mpr fun _ ha hb => (mem_filter.mp (mem_inter.mp hb).2).2
        (mem_filter.mp (mem_inter.mp ha).2).2
    rw [← Nat.cast_add,← card_union_of_disjoint hd,← ht,← nsmul_one,
      ← sum_const,← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rcases q.flow_eq_zero_or_one a with h|h <;>
      simp [List.mem_toFinset,← q.flow_eq_one_iff_mem,h]
  have hd (T : Finset A) :
      (outCut tail head S ∩ T).card + (inCut tail head S ∩ T).card ≤ T.card := by
    have hd : Disjoint (outCut tail head S ∩ T) (inCut tail head S ∩ T) :=
      disjoint_left.mpr fun _ ha hb =>
        (mem_filter.mp (mem_inter.mp hb).1).2.1 (mem_filter.mp (mem_inter.mp ha).1).2.1
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have eq := crossing_identity tail head q.flow S
  simp_rw [q.div_flow] at eq
  rw [sum_endpointBalance,he,he] at eq
  have := hd (active x D b q)
  have := hd (spare x D b q)
  split_ifs at eq <;> omega

/-- Every covering path to the pool is long if supported routing fails. -/
theorem Data.length (h : Data tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Covers x (D+b) q)
    (bad : ∀ N, ¬BluePrefix.Realizes tail head s u f x D b N) :
    ∃ m : ℕ, D < m * (D-b) ∧ 2*m ≤ q.arcs.length ∧
      2*m ≤ (active x D b q).card + 3 ∧ 3 ≤ (spare x D b q).card := by
  obtain ⟨S,hs⟩ := h.obstruction hg hu hf hq bad false
  obtain ⟨T,ht⟩ := h.obstruction hg hu hf hq bad true
  simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
  let i := (inCut tail head S ∩ spare x D b q).card
  let o := (outCut tail head S ∩ active x D b q).card
  have hio : i ≤ o := by
    by_contra! hn
    have hh : (o : ℝ) ≤ (i : ℝ) := by exact_mod_cast hn.le
    have hl := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.bu.le)
    unfold o i at hl
    linarith [h.bp]
  have hT : (outCut tail head T ∩ active x D b q).card + 1 <
      (inCut tail head T ∩ spare x D b q).card := by
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,Nat.cast_one]
    apply (mul_lt_mul_iff_left₀ h.bp).mp
    linarith
  have ha := (balance q x D b S).1
  have hd := (balance q x D b T).2
  have he : (active x D b q).card + (spare x D b q).card = q.arcs.length := by
    rw [active,spare,card_filter_add_card_filter_not,List.toFinset_card_of_nodup q.arc_nodup]
  refine ⟨o-i+1,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hio]
    unfold o i
    linarith
  unfold o i
  omega

end Msverify.K3.Pooled
