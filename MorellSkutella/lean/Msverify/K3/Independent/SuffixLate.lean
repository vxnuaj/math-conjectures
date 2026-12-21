/- A late loss inequality for every supported light continuation
after a large crossing. -/
import Msverify.K3.Independent.SuffixCharge
import Msverify.K3.Independent.FrontierSplice
import Msverify.K3.Independent.Depth

namespace Msverify.K3.Independent.Suffix.Late

open Finset Omit Frontier Q2.JointFractional

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {H : A}
  {P : DirectedPath tail head I.source (I.terminal 2)} {C : Finset V}

/-- Use any counted prefix passing through H, then take exactly
the prescribed suffix. -/
theorem connect (h : Split X C H) (hh : P.flow H = 1)
    (g : Count X P) (hg : ∀ a, tail a ∉ C → P.flow a ≤ g.value a) :
    ∃ R : DirectedPath tail head I.source (I.terminal 2), R.flow H = 1 ∧
      (∀ a, R.flow a ≤ g.value a) ∧ ∀ a, tail a ∉ C → R.flow a = P.flow a := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have high := large g H hh h.high
  obtain ⟨q,hq⟩ := three_paths I.dag I.terminal_ne_source (nn g) g.div_value
  have hex : ∃ i, (q i).flow H = 1 := by
    by_contra hn
    have hz (i) := ((q i).flow_eq_zero_or_one H).resolve_right fun h1 => hn ⟨i,h1⟩
    rw [← hq] at high
    simp [pathLoad,hz] at high
  obtain ⟨i,hi⟩ := hex
  let z := early tail C (q i).flow
  have hz (a) : 0 ≤ z a := by
    unfold z early
    split <;> first | exact le_rfl | exact (q i).flow_nonneg a
  obtain ⟨p,hp⟩ := exists_directedPath_eq_integerUnitFlow tail head (h.ne hH) I.dag z hz
    (early_path h.init h.src (h.dest i) (q i) hH hi)
  have hs : Supported (early tail C (fun _ => (1:ℝ))) p := by
    intro a ha
    rw [← hp] at ha
    by_cases hc : tail a ∈ C
    · simp [early,hc]
    simp [z,early,hc] at ha
  obtain ⟨R,hR⟩ := splice I.dag h.init h.src (h.dest 2) P hH hh p hs
  refine ⟨R,by simpa [hR,← hp,z,early,h.left] using hi,fun a => ?_,
    fun a ha => by rw [hR,if_neg ha]⟩
  rw [hR]
  split
  · rename_i hc
    rw [← hp,show z a = (q i).flow a from if_pos hc,← hq,pathLoad]
    have := (q 0).flow_nonneg a
    have := (q 1).flow_nonneg a
    have := (q 2).flow_nonneg a
    fin_cases i <;> simp <;> omega
  exact hg _ ‹_›

theorem solve (h : Split X C H) (hh : P.flow H = 1) (hp : Supported X.aggregate P)
    (g : Count X P) (hg : ∀ a, tail a ∉ C → P.flow a ≤ g.value a) :
    ∃ q, FinalGood tail head X q := by
  obtain ⟨R,hR,hg',hr⟩ := connect h hh g hg
  obtain ⟨q,hq,hn⟩ := extend_third I.dag I.terminal_ne_source g.div_value R hg'
  have hl : Frontier.Late X C q := by
    intro a ha
    have hw := IntegralBoxFlow.floorCeil_error_lt_one tail head g a
    have heq : routingLoad tail head I.demand q a - X.aggregate a =
        ((g.value a : ℝ) - shift X P a) * I.d2 := by
      rw [routingLoad,Fin.sum_univ_three,← hn,pathLoad,hq,hr a ha,sub_mul,
        shift,div_mul_cancel₀ _ I.d2_pos.ne']
      change I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
        I.d3 * (P.flow a : ℝ) - X.aggregate a = _
      rw [h.tied]
      push_cast
      ring
    rw [heq,abs_mul,abs_of_pos I.d2_pos,h.tied]
    exact mul_le_of_le_one_left I.d2_pos.le hw.le
  have hc : Cross X C q := by
    intro i a _ hi
    by_contra hn'
    have h0 := ((X.isFractional tail head).1 a).antisymm (not_lt.mp hn')
    have hz := (P.flow_eq_zero_or_one a).resolve_right fun h1 => hn' (hp a h1)
    have hu := g.le_upper a
    rw [← hn] at hu
    simp [pathLoad,shift,hz,← h0] at hu
    have := (q 0).flow_nonneg a
    have := (q 1).flow_nonneg a
    have := (q 2).flow_nonneg a
    fin_cases i <;> simp at hi <;> omega
  apply h.red q hl hc (hq ▸ hR)
  have hh' := large g H hh h.high
  rw [← hn,pathLoad,hq,hR] at hh'
  have := (q 0).flow_le_one H
  have := (q 1).flow_le_one H
  omega

variable (X P C)

noncomputable def charge (a : A) : ℝ :=
  if tail a ∉ C ∧ P.flow a = 1 then I.d3 - min (X.aggregate a) I.d3 else 0

noncomputable def entry (S : Finset V) : Finset A :=
  (inCut tail head S).filter fun a => tail a ∉ C ∧ P.flow a = 1 ∧ X.aggregate a < I.d3

noncomputable def active (S : Finset V) : Finset A :=
  (outCut tail head S).filter fun a => tail a ∉ C ∧ P.flow a = 1 ∧ a ∉ spare X P

noncomputable def lateSpare : Finset A := (spare X P).filter fun a => tail a ∉ C

omit [Fintype V] in
theorem nonneg_charge (a : A) : 0 ≤ charge X P C a := by
  unfold charge
  split
  · exact sub_nonneg.mpr (min_le_right ..)
  exact le_rfl

omit [Fintype V] in
theorem charge_sum (S : Finset V) :
    ∑ a ∈ inCut tail head S, charge X P C a =
      ∑ a ∈ entry X P C S, (I.d3 - X.aggregate a) := by
  rw [entry,sum_filter]
  refine sum_congr rfl (fun a _ => ?_)
  by_cases ha : X.aggregate a < I.d3
  · simp [charge,ha,min_eq_left ha.le]
  simp [charge,ha,min_eq_right (not_lt.mp ha)]

theorem upper (hp : Supported X.aggregate P) (a : A) :
    (shift X P a - (⌈shift X P a⌉ : ℝ)) * I.d2 ≤
      -charge X P C a - if tail a ∉ C ∧ P.flow a = 1 ∧ a ∉ spare X P then I.d3 else 0 := by
  have hle := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Int.le_ceil (shift X P a))) I.d2_pos.le
  by_cases hc : tail a ∈ C
  · simpa [charge,hc] using hle
  by_cases ha : P.flow a = 1
  · by_cases hx : X.aggregate a < I.d3
    · have hs : a ∈ spare X P := mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem a).mp ha),
          fun h => h.1.not_ge hx.le,fun h => by linarith [h.1,I.d2_pos]⟩
      have ht : 0 < shift X P a := by
        rw [shift,ha,Int.cast_one,mul_one]
        exact div_pos (add_pos_of_pos_of_nonneg (hp a ha) (sub_nonneg.mpr I.d3_le_d2)) I.d2_pos
      have h1 : (1:ℝ) ≤ ⌈shift X P a⌉ := by
        have h1 : (0:ℤ) < ⌈shift X P a⌉ := by rwa [Int.lt_ceil,Int.cast_zero]
        exact_mod_cast (show (1:ℤ) ≤ ⌈shift X P a⌉ by omega)
      have hh : shift X P a * I.d2 = X.aggregate a + (I.d2-I.d3) := by
        rw [shift,ha,Int.cast_one,mul_one,div_mul_cancel₀ _ I.d2_pos.ne']
      simp [charge,hc,ha,hs,min_eq_left hx.le]
      rw [sub_mul]
      linarith [mul_le_mul_of_nonneg_right h1 I.d2_pos.le]
    by_cases hs : a ∈ spare X P
    · simpa [charge,hc,ha,hs,min_eq_right (not_lt.mp hx)] using hle
    simpa [charge,hc,ha,hs,min_eq_right (not_lt.mp hx)] using credit X P a ha hs
  simpa [charge,ha] using hle


variable {X P C}

/-- A positive loss at an entry incurs an equal credit if that arc
is instead an exit. Every active exit gives a further b. -/
theorem loss_cut (h : Split X C H) (hh : P.flow H = 1) (hp : Supported X.aggregate P)
    (bad : Depth.Fails X) :
    ∃ S : Finset V,
      I.d2 + (active X P C S).card * I.d3 ≤
        (∑ a ∈ inCut tail head S, charge X P C a) -
        (∑ a ∈ outCut tail head S, charge X P C a) := by
  by_contra! hn
  let L (a : A) := if tail a ∈ C then ⌊shift X P a⌋ else max ⌊shift X P a⌋ (P.flow a)
  let U (a : A) := -charge X P C a -
    if tail a ∉ C ∧ P.flow a = 1 ∧ a ∉ spare X P then I.d3 else 0
  have low (a : A) : ⌊shift X P a⌋ ≤ L a ∧
      ((L a : ℝ) - shift X P a) * I.d2 ≤ charge X P C a := by
    refine ⟨by unfold L; split <;> simp,?_⟩
    by_cases h0 : L a ≤ ⌊shift X P a⌋
    · have hle := (Int.cast_le (R := ℝ)).mpr h0
      exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hle.trans (Int.floor_le _))) I.d2_pos.le).trans (nonneg_charge X P C a)
    have ht : tail a ∉ C := by intro hc; simp [L,hc] at h0
    have h1 : P.flow a = 1 := by
      have := Int.floor_nonneg.mpr (nonneg X P a)
      have := P.flow_eq_zero_or_one a
      unfold L at h0
      rw [if_neg ht] at h0
      omega
    have heq : L a = 1 := by
      unfold L at h0 ⊢
      rw [if_neg ht,h1] at h0 ⊢
      omega
    rw [heq,Int.cast_one,sub_mul,shift,h1,Int.cast_one,mul_one,div_mul_cancel₀ _ I.d2_pos.ne']
    simp [charge,h1,ht]
    linarith [min_le_left (X.aggregate a) I.d3]
  have high (a : A) : ⌈shift X P a⌉ ≤ ⌈shift X P a⌉ ∧
      (shift X P a - (⌈shift X P a⌉ : ℝ)) * I.d2 ≤ U a := ⟨le_rfl,upper X P C hp a⟩
  have hlu (a : A) : L a ≤ ⌈shift X P a⌉ := by
    unfold L
    split
    · exact Int.floor_le_ceil _
    refine max_le (Int.floor_le_ceil _) ?_
    rcases P.flow_eq_zero_or_one a with ha|ha
    · rw [ha]
      exact (Int.floor_nonneg.mpr (nonneg X P a)).trans (Int.floor_le_ceil _)
    rw [ha]
    have h1 : (0:ℤ) < ⌈shift X P a⌉ := by
      rw [Int.lt_ceil,Int.cast_zero,shift,ha,Int.cast_one,mul_one]
      exact div_pos (add_pos_of_pos_of_nonneg (hp a ha) (sub_nonneg.mpr I.d3_le_d2)) I.d2_pos
    omega
  obtain ⟨g,hg⟩ := pick X P h.tied L _ _ U low high hlu (by
    intro S
    have he : ∑ a ∈ outCut tail head S, U a = -(∑ a ∈ outCut tail head S, charge X P C a) -
        (active X P C S).card * I.d3 := by
      rw [← nsmul_eq_mul,← sum_const,active,sum_filter]
      simp only [U,sum_sub_distrib,sum_neg_distrib]
    rw [he]
    linarith [hn S])
  refine bad (solve h hh hp g (fun a ha => le_trans ?_ (hg a).1))
  rw [show L a = max ⌊shift X P a⌋ (P.flow a) from if_neg ha]
  exact le_max_right _ _

/-- Truncate the edge values of the light suffix at b, and add a
boundary value b at either end. The sum of positive rises is at least D. -/
theorem variation (h : Split X C H) (hh : P.flow H = 1) (hp : Supported X.aggregate P)
    (bad : Depth.Fails X) :
    I.d2 ≤ ∑ v, max 0 (- div tail head (charge X P C) v) := by
  obtain ⟨S,hS⟩ := loss_cut h hh hp bad
  have he := crossing_identity tail head (charge X P C) S
  have hle : ∑ v ∈ S, -div tail head (charge X P C) v ≤
      ∑ v, max 0 (-div tail head (charge X P C) v) :=
    le_trans (sum_le_sum fun _ _ => le_max_right _ _) (sum_le_univ_sum_of_nonneg
      (fun _ => le_max_left _ _))
  rw [sum_neg_distrib] at hle
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (active X P C S).card) I.d3_pos.le]

omit [Fintype V] in
theorem crossing (h : Split X C H) (hh : P.flow H = 1) (S : Finset V) :
    (entry X P C S).card ≤
      (active X P C S).card + (outCut tail head S ∩ lateSpare X P C).card + 1 := by
  let W (a : A) := P.flow a - early tail C P.flow a
  let T (A' : Finset A) := A'.filter fun a => tail a ∉ C ∧ P.flow a = 1
  have hsub : entry X P C S ⊆ T (inCut tail head S) :=
    fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1,
      (mem_filter.mp ha).2.2.1⟩
  have heq : T (outCut tail head S) =
      active X P C S ∪ (outCut tail head S ∩ lateSpare X P C) := by
    ext a
    simp only [T,active,lateSpare,mem_union,mem_inter,mem_filter]
    have ha : a ∈ spare X P → P.flow a = 1 := fun ha =>
      (P.flow_eq_one_iff_mem _).mpr (List.mem_toFinset.mp (mem_filter.mp ha).1)
    tauto
  have hdis : Disjoint (active X P C S) (outCut tail head S ∩ lateSpare X P C) := by
    exact disjoint_left.mpr fun a ha hb =>
      (mem_filter.mp ha).2.2.2 (mem_filter.mp (mem_inter.mp hb).2).1
  have hw (U : Finset A) : ∑ a ∈ U, W a = ((T U).card : ℤ) := by
    unfold T
    rw [← nsmul_one,← sum_const,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    rcases P.flow_eq_zero_or_one a with he|he <;>
      by_cases hc : tail a ∈ C <;> simp [W,early,he,hc]
  have hd (v) : div tail head W v = endpointBalance (head H) (I.terminal 2) 1 v := by
    have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
    have he : div tail head W v = div tail head P.flow v -
        div tail head (early tail C P.flow) v := by
      simp only [div,W,sum_sub_distrib]
      ring
    rw [he,P.div_flow,early_path h.init h.src (h.dest 2) P hH hh]
    unfold endpointBalance
    ring
  have hc := crossing_identity tail head W S
  simp_rw [hd] at hc
  rw [sum_endpointBalance,hw,hw,heq,card_union_of_disjoint hdis] at hc
  have := card_le_card hsub
  split_ifs at hc <;> omega


theorem spare_cut (h : Split X C H) (hh : P.flow H = 1) (hp : Supported X.aggregate P)
    (bad : Depth.Fails X) :
    ∃ (S : Finset V) (n : ℕ), I.d2 < n * I.d3 ∧
      n ≤ (entry X P C S).card ∧ n ≤ (outCut tail head S ∩ lateSpare X P C).card + 1 ∧
      I.d2 + (active X P C S).card * I.d3 ≤
        (∑ a ∈ inCut tail head S, charge X P C a) -
        (∑ a ∈ outCut tail head S, charge X P C a) := by
  obtain ⟨S,hS⟩ := loss_cut h hh hp bad
  let G := entry X P C S
  let K := active X P C S
  have hz : 0 ≤ (K.card : ℝ) * I.d3 := mul_nonneg (by positivity) I.d3_pos.le
  have hle : I.d2 + (K.card : ℝ) * I.d3 ≤ ∑ a ∈ G, (I.d3 - X.aggregate a) := by
    rw [charge_sum] at hS
    have he := sum_nonneg (s := outCut tail head S) (fun a _ => nonneg_charge X P C a)
    exact hS.trans (sub_le_self _ he)
  have hn : G.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp,sum_empty] at hle
    linarith [I.d2_pos]
  have hi : I.d2 + (K.card : ℝ) * I.d3 < G.card * I.d3 := by
    refine hle.trans_lt ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty hn
      (fun a ha => sub_lt_self _ (hp a (mem_filter.mp ha).2.2.1))
  have hlt : K.card ≤ G.card := by
    by_contra! h
    have he : (G.card : ℝ) < K.card := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right he.le I.d3_pos.le,I.d2_pos]
  refine ⟨S,G.card - K.card,?_,Nat.sub_le _ _,?_,hS⟩
  · rw [Nat.cast_sub hlt,sub_mul]
    linarith
  unfold G K
  have := crossing h hh S
  omega

theorem spare_bound (h : Split X C H) (hh : P.flow H = 1) (hp : Supported X.aggregate P)
    (bad : Depth.Fails X) :
    ∃ n : ℕ, I.d2 < n * I.d3 ∧ 2*n-1 ≤ (lateSpare X P C).card := by
  obtain ⟨S,n,hn,hg,ho,_⟩ := spare_cut h hh hp bad
  have hd : Disjoint (entry X P C S) (outCut tail head S ∩ lateSpare X P C) := by
    exact disjoint_left.mpr fun a ha hb =>
      (mem_filter.mp (mem_filter.mp ha).1).2.1
        (mem_filter.mp (mem_inter.mp hb).1).2.1
  have hs : entry X P C S ∪ (outCut tail head S ∩ lateSpare X P C) ⊆ lateSpare X P C := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · obtain ⟨_,hc,h1,hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem _).mp h1),
        fun h => h.1.not_ge hx.le,fun h => by linarith [h.1,I.d2_pos]⟩,hc⟩
    exact (mem_inter.mp ha).2
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  exact ⟨n,hn,by omega⟩

end Msverify.K3.Independent.Suffix.Late
