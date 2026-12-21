/- Counting strict high entries and middle exits on a covering path. -/
import Msverify.K3.Independent.MiddleCharge
import Msverify.K3.Independent.FrontierSplice

namespace Msverify.K3.Independent.Suffix.Heights

open Finset Omit Depth MiddleCharge Q2.JointFractional Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}
  {C : Finset V} {H : A}

variable (X P)

noncomputable def heights : Finset A :=
  univ.filter fun a => P.flow a = 1 ∧
    I.d2+I.d3 < X.aggregate a ∧ X.aggregate a < 2*I.d2

noncomputable def floor (a : A) : ℤ :=
  if X.aggregate a ≤ I.d2 then 0 else low (shift X P a)

omit [Fintype V] in
theorem floor_le (a : A) : 0 ≤ floor X P a ∧ floor X P a ≤ low (shift X P a) := by
  have hl : 0 ≤ low (shift X P a) := le_max_left _ _
  unfold floor
  split <;> exact ⟨by omega,by omega⟩

variable {X P}

theorem solves (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (N : A → ℤ) (hn : ∀ e, floor X P e ≤ N e ∧ N e ≤ cap X P e)
    (hd : ∀ v, div tail head N v = allBalance I.source I.terminal v) :
    ∃ p, FinalGood tail head X p := by
  obtain ⟨p,hr⟩ := three_paths I.dag I.terminal_ne_source
    (fun e => (floor_le X P e).1.trans (hn e).1) hd
  let L (e) := max (low (shift X P e)) (N e)
  have hL (e) : low (shift X P e) ≤ L e ∧ L e ≤ ⌈shift X P e⌉ :=
    ⟨le_max_left _ _,(max_le (upper_cap X P e).1 (hn e).2).trans (upper_cap X P e).2.1⟩
  have hs (a) : (p 2).flow a ≤ L a := by
    apply le_trans _ (le_max_right _ _)
    rw [← hr,pathLoad]
    exact le_add_of_nonneg_left (add_nonneg ((p 0).flow_nonneg a) ((p 1).flow_nonneg a))
  refine ⟨p,fun a => ?_⟩
  have hl : X.aggregate a ≤ I.d2 + I.d2 * ((p 0).flow a : ℝ) +
      I.d2 * ((p 1).flow a : ℝ) + I.d3 * ((p 2).flow a : ℝ) := by
    by_cases h : X.aggregate a ≤ I.d2
    · have hn (i) : (0:ℝ) ≤ (p i).flow a := by exact_mod_cast (p i).flow_nonneg a
      linarith [mul_nonneg I.d2_pos.le (hn 0),mul_nonneg I.d2_pos.le (hn 1),
        mul_nonneg I.d3_pos.le (hn 2)]
    have hl := lower_safe hp hL (p 2) hs a
    have hh := (hn a).1
    rw [floor,if_neg h] at hh
    rw [show L a = N a from max_eq_right hh,← hr,pathLoad] at hl
    push_cast at hl
    linarith
  have hu := (hn a).2
  have h1 : X.aggregate a < I.d2 → N a ≤ 1 := by
    intro h
    rw [cap,if_pos h] at hu
    exact hu.trans (min_le_left _ _)
  have h2 : X.aggregate a ≤ I.d2+I.d3 → N a ≤ 2 := by
    intro h
    apply (hu.trans (upper_cap X P a).2.1).trans
    rw [Int.ceil_le,shift,div_le_iff₀ I.d2_pos]
    rcases P.flow_eq_zero_or_one a with hq|hq <;> rw [hq] <;> push_cast <;>
      linarith [I.d3_le_d2]
  have hx := (X.isFractional tail head).1 a
  rw [← hr,pathLoad] at h1 h2
  rw [abs_le,routingLoad,Fin.sum_univ_three]
  change -I.d1 ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ∧
    I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ≤ _
  constructor
  · rw [he]; linarith
  have := I.d3_le_d2
  have := I.d3_pos
  rcases (p 0).flow_eq_zero_or_one a with hp0|hp0 <;>
    rcases (p 1).flow_eq_zero_or_one a with hp1|hp1 <;>
    rcases (p 2).flow_eq_zero_or_one a with hp2|hp2 <;>
    norm_num [hp0,hp1,hp2] at h1 h2 ⊢ <;> grind


theorem slack (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (he : I.d1 = I.d2) (a : A) :
    ((floor X P a : ℝ) - shift X P a) * I.d2 ≤
      (if a ∈ heights X P then 2*I.d2 - X.aggregate a else 0) -
      (if a ∈ P.arcs.toFinset then I.d2-I.d3 else 0) -
      (if a ∈ mids X P then X.aggregate a else 0) := by
  have hu := entry X P he a
  have hf := mul_le_mul_of_nonneg_right
    (Int.cast_le (R := ℝ) |>.mpr (floor_le X P a).2) I.d2_pos.le
  by_cases h : P.flow a = 1
  · have hP : a ∈ P.arcs.toFinset := List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem _).mp h)
    rw [if_pos hP]
    have hw : shift X P a * I.d2 = X.aggregate a + (I.d2-I.d3) := by
      rw [shift,h,Int.cast_one,mul_one,div_mul_cancel₀ _ I.d2_pos.ne']
    by_cases hb : X.aggregate a ≤ I.d2
    · have hh : a ∉ heights X P := fun ha => by
        linarith [(mem_filter.mp ha).2.2.1,I.d3_pos]
      rw [floor,if_pos hb,Int.cast_zero,if_neg hh,sub_mul,hw]
      split <;> linarith [(X.isFractional tail head).1 a]
    have hm : a ∉ mids X P := fun ha => hb (mem_filter.mp ha).2.2.2.le
    rw [if_neg hm,sub_zero]
    by_cases hh : a ∈ heights X P
    · have ht := (mem_filter.mp hh).2.2.2
      have hl : low (shift X P a) ≤ 2 := by
        apply floor_bound (by decide)
        rw [← mul_le_mul_iff_left₀ I.d2_pos,hw]
        push_cast
        linarith [I.d3_pos]
      have hx : (floor X P a : ℝ) ≤ 2 := by exact_mod_cast (floor_le X P a).2.trans hl
      rw [if_pos hh,sub_mul,hw]
      linarith [mul_le_mul_of_nonneg_right hx I.d2_pos.le]
    have hs : a ∈ spare X P := mem_filter.mpr ⟨hP,fun z => hb z.2.le,
      fun z => hh (mem_filter.mpr ⟨mem_univ _,h,z⟩)⟩
    rw [if_pos hs] at hu
    rw [if_neg hh]
    linarith
  have hf' : a ∉ P.arcs.toFinset := fun ha =>
    h ((P.flow_eq_one_iff_mem _).mpr (List.mem_toFinset.mp ha))
  have he' : a ∉ spare X P := fun ha => hf' (mem_filter.mp ha).1
  have hi : a ∉ heights X P := fun ha => h (mem_filter.mp ha).2.1
  have hm : a ∉ mids X P := fun ha => h (mem_filter.mp ha).2.1
  rw [if_neg he'] at hu
  rw [if_neg hi,if_neg hf',if_neg hm]
  linarith


/-- Exact middle entries are also credited. -/
theorem obstruction (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ S : Finset V,
      I.d2 + (inCut tail head S ∩ P.arcs.toFinset).card * (I.d2-I.d3) +
        (∑ a ∈ inCut tail head S ∩ mids X P, X.aggregate a) ≤
      (∑ a ∈ inCut tail head S ∩ heights X P, (2*I.d2-X.aggregate a)) +
        ∑ a ∈ outCut tail head S ∩ mids X P, (X.aggregate a-I.d3) := by
  by_contra! hn
  have hb : ∑ v, allBalance I.source I.terminal v = 0 := by
    simp [allBalance,sum_add_distrib,sum_endpointBalance]
  have hc (S : Finset V) : ∑ v ∈ S, allBalance I.source I.terminal v ≤
      (∑ a ∈ outCut tail head S, cap X P a) - ∑ a ∈ inCut tail head S, floor X P a := by
    have hl := sum_le_sum (s := inCut tail head S) fun a _ => slack X P he a
    have hu := sum_le_sum (s := outCut tail head S) fun a _ => (upper_cap X P a).2.2
    rw [← sum_mul,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_filter,
      ← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
      filter_mem_eq_inter,sum_const,nsmul_eq_mul] at hl
    rw [← sum_mul,sum_sub_distrib,← sum_filter,filter_mem_eq_inter] at hu
    have hh := add_le_add hl hu
    rw [← add_mul] at hh
    have ht := (mul_lt_mul_iff_left₀ I.d2_pos).mp
      (hh.trans_lt (lt_of_lt_of_eq (by linarith [hn S] : _ < I.d2) (one_mul I.d2).symm))
    apply Int.lt_add_one_iff.mp
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    simp_rw [← balance X P he]
    rw [crossing_identity]
    linarith
  obtain ⟨N,hN,hd⟩ := boundedTransshipment_of_cut tail head
    (fun a => ((floor_le X P a).2.trans (upper_cap X P a).1)) hb hc
  exact bad (solves he hp N hN hd)

omit [Fintype V] in
theorem height_sub (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) : heights X P ⊆ P.arcs.toFinset :=
  fun a h => List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem a).mp (mem_filter.mp h).2.1)

omit [Fintype V] in
theorem mids_sub (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) : mids X P ⊆ P.arcs.toFinset :=
  fun a h => List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem a).mp (mem_filter.mp h).2.1)


/-- Each entry costs one, while only a strict high entry or a middle
exit can earn one. The weighted inequality is strict after rounding. -/
theorem tally (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ (S : Finset V) (m : ℕ), I.d2 < m * (I.d2-I.d3) ∧
      m + (inCut tail head S ∩ P.arcs.toFinset).card ≤
        (inCut tail head S ∩ heights X P).card + (outCut tail head S ∩ mids X P).card := by
  obtain ⟨S,h⟩ := obstruction he hp bad
  let E := (inCut tail head S ∩ P.arcs.toFinset).card
  let G := inCut tail head S ∩ heights X P
  let M := outCut tail head S ∩ mids X P
  have h0 : I.d2 + E * (I.d2-I.d3) ≤
      (∑ a ∈ G, (2*I.d2-X.aggregate a)) + ∑ a ∈ M, (X.aggregate a-I.d3) :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun a _ => (X.isFractional tail head).1 a)) h
  have hh (a) (ha : a ∈ G) : 2*I.d2-X.aggregate a < I.d2-I.d3 := by
    linarith [(mem_filter.mp (mem_inter.mp ha).2).2.2.1]
  have hm (a) (ha : a ∈ M) : X.aggregate a-I.d3 < I.d2-I.d3 :=
    sub_lt_sub_right (mem_filter.mp (mem_inter.mp ha).2).2.2.2 _
  have hn : I.d2 + E * (I.d2-I.d3) < (↑(G.card + M.card) : ℝ) * (I.d2-I.d3) := by
    rw [Nat.cast_add,add_mul]
    apply h0.trans_lt
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
    rcases G.eq_empty_or_nonempty with he|hg
    · have hne : M.Nonempty := by
        by_contra! he'
        rw [he,he',sum_empty,sum_empty] at h0
        linarith [I.d2_pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) E) (sub_nonneg.mpr I.d3_le_d2)]
      exact add_lt_add_of_le_of_lt (sum_le_sum fun a ha => (hh a ha).le)
        (sum_lt_sum_of_nonempty hne hm)
    exact add_lt_add_of_lt_of_le (sum_lt_sum_of_nonempty hg hh)
      (sum_le_sum fun a ha => (hm a ha).le)
  have hle : E ≤ G.card + M.card := by
    by_contra! ht
    have hle : (↑(G.card + M.card) : ℝ) ≤ E := by exact_mod_cast ht.le
    linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr I.d3_le_d2),I.d2_pos]
  refine ⟨S,G.card + M.card - E,?_,le_of_eq (Nat.sub_add_cancel hle)⟩
  rw [Nat.cast_sub hle,sub_mul]
  linarith

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem sum_path (P : DirectedPath tail head I.source (I.terminal 2)) (T : Finset A) :
    ∑ a ∈ T, P.flow a = ((T ∩ P.arcs.toFinset).card : ℤ) := by
  rw [← nsmul_one,← sum_const,← filter_mem_eq_inter,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rcases P.flow_eq_zero_or_one a with h|h <;>
    simp [List.mem_toFinset,← P.flow_eq_one_iff_mem,h]

omit [Fintype V] in
theorem crossing (P : DirectedPath tail head I.source (I.terminal 2)) (S : Finset V) :
    (outCut tail head S ∩ P.arcs.toFinset).card ≤
      (inCut tail head S ∩ P.arcs.toFinset).card + 1 := by
  have hd := crossing_identity tail head P.flow S
  simp_rw [P.div_flow] at hd
  rw [sum_endpointBalance,sum_path,sum_path] at hd
  split_ifs at hd <;> omega


theorem high_cut (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ (S : Finset V) (m : ℕ), I.d2 < m * (I.d2-I.d3) ∧
      m ≤ (outCut tail head S ∩ mids X P).card ∧
      m ≤ (inCut tail head S ∩ heights X P).card + 1 ∧
      m + (inCut tail head S ∩ P.arcs.toFinset).card ≤
        (inCut tail head S ∩ heights X P).card + (outCut tail head S ∩ mids X P).card := by
  obtain ⟨S,m,hm,h⟩ := tally he hp bad
  have hh := card_le_card (inter_subset_inter (Subset.refl (inCut tail head S)) (height_sub X P))
  have ho := card_le_card (inter_subset_inter (Subset.refl (outCut tail head S)) (mids_sub X P))
  have hc := crossing P S
  exact ⟨S,m,hm,by omega,by omega,h⟩

theorem high_bound (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ m : ℕ, I.d2 < m * (I.d2-I.d3) ∧
      m ≤ (mids X P).card ∧ m ≤ (heights X P).card + 1 := by
  obtain ⟨S,m,hm,hg,hh,_⟩ := high_cut he hp bad
  exact ⟨m,hm,hg.trans (card_le_card inter_subset_right),
    hh.trans (Nat.add_le_add_right (card_le_card inter_subset_right) 1)⟩


omit [Fintype V] in
theorem split_balance (h : Split X C H) (hh : P.flow H = 1) (S : Finset V) :
    let T (a : A) := tail a ∈ C
    let E := inCut tail head S ∩ P.arcs.toFinset
    let O := outCut tail head S ∩ P.arcs.toFinset
    (O.filter T).card ≤ (E.filter T).card + (if head H ∈ S then 0 else 1) ∧
    (O.filter fun a => ¬ T a).card ≤
      (E.filter fun a => ¬ T a).card + (if head H ∈ S then 1 else 0) := by
  let T (a : A) := tail a ∈ C
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have he (U : Finset A) : ∑ a ∈ U, early tail C P.flow a =
      (((U ∩ P.arcs.toFinset).filter T).card : ℤ) := by
    have hf : (U ∩ P.arcs.toFinset).filter T = (U.filter T) ∩ P.arcs.toFinset := by
      ext a
      simp [and_right_comm]
    rw [hf,← sum_path,sum_filter]
    rfl
  have hd := crossing_identity tail head (early tail C P.flow) S
  simp_rw [early_path h.init h.src (h.dest 2) P hH hh] at hd
  rw [sum_endpointBalance,he,he] at hd
  have ht := crossing_identity tail head P.flow S
  simp_rw [P.div_flow] at ht
  rw [sum_endpointBalance,sum_path,sum_path] at ht
  have ho := card_filter_add_card_filter_not (s := outCut tail head S ∩ P.arcs.toFinset) T
  have hi := card_filter_add_card_filter_not (s := inCut tail head S ∩ P.arcs.toFinset) T
  dsimp only [T] at hd ho hi ⊢
  split_ifs at hd ht ⊢ <;> omega

omit [Fintype V] in
theorem placed (h : Split X C H) (hh : P.flow H = 1)
    {m : ℕ} {S : Finset V} (hb : m + (inCut tail head S ∩ P.arcs.toFinset).card ≤
      (inCut tail head S ∩ heights X P).card + (outCut tail head S ∩ mids X P).card) :
    let G := inCut tail head S ∩ heights X P
    let M := outCut tail head S ∩ mids X P
    m ≤ (M.filter fun a => tail a ∈ C).card + (G.filter fun a => tail a ∉ C).card +
        (if head H ∈ S then 1 else 0) ∧
    m ≤ (G.filter fun a => tail a ∈ C).card + (M.filter fun a => tail a ∉ C).card +
        (if head H ∈ S then 0 else 1) := by
  let T (a : A) := tail a ∈ C
  let E := inCut tail head S ∩ P.arcs.toFinset
  let O := outCut tail head S ∩ P.arcs.toFinset
  let G := inCut tail head S ∩ heights X P
  let M := outCut tail head S ∩ mids X P
  have hG : G ⊆ E := inter_subset_inter (Subset.refl _) (height_sub X P)
  have hM : M ⊆ O := inter_subset_inter (Subset.refl _) (mids_sub X P)
  have ha := card_le_card (filter_subset_filter T hG)
  have hb' := card_le_card (filter_subset_filter (fun a => ¬ T a) hG)
  have hc := card_le_card (filter_subset_filter T hM)
  have hd := card_le_card (filter_subset_filter (fun a => ¬ T a) hM)
  have hE := card_filter_add_card_filter_not (s := E) T
  have hG' := card_filter_add_card_filter_not (s := G) T
  have hM' := card_filter_add_card_filter_not (s := M) T
  obtain ⟨hf,hg⟩ := split_balance h hh S
  dsimp only [T,E,O,G,M] at ha hb' hc hd hE hG' hM' hg ⊢
  omega


/-- In particular at the last strict high splitting arc, the prefix
already has m−1 middle exits, as well as m−1 strict high entries. -/
theorem prefix_cut (h : Split X C H) (hh : P.flow H = 1)
    (last : ∀ a ∈ heights X P, tail a ∈ C)
    (hp : Covers X.aggregate (I.d2+I.d3) P) (bad : Fails X) :
    ∃ (S : Finset V) (m : ℕ), I.d2 < m * (I.d2-I.d3) ∧
      m ≤ (outCut tail head S ∩ mids X P).card ∧
      m ≤ (inCut tail head S ∩ heights X P).card + 1 ∧
      m ≤ ((outCut tail head S ∩ mids X P).filter fun a => tail a ∈ C).card + 1 := by
  obtain ⟨S,m,hm,ho,hi,hb⟩ := high_cut h.tied hp bad
  have hz : ((inCut tail head S ∩ heights X P).filter fun a => tail a ∉ C) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    exact h2 (last a (mem_inter.mp h1).2)
  have he := (placed h hh hb).1
  rw [hz,card_empty] at he
  exact ⟨S,m,hm,ho,hi,by split at he <;> omega⟩

end Msverify.K3.Independent.Suffix.Heights
