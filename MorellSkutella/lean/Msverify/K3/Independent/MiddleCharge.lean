/- Complementary cut charge for the unprescribed light path. -/
import Msverify.K3.Independent.Depth
import Msverify.K3.Independent.SuffixCharge

namespace Msverify.K3.MiddleCharge

open Q2.JointFractional Independent.Suffix Omit Finset Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}

noncomputable def cap (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (e : A) : ℤ :=
  if X.aggregate e < I.d2 then min 1 ⌈shift X P e⌉ else ⌈shift X P e⌉

theorem floor_bound {z : ℝ} {k : ℤ} (hk : 0 ≤ k) (hz : z ≤ (k:ℝ)+1) :
    low z ≤ k := by
  have hc : ⌈z⌉ ≤ k+1 := Int.ceil_le.mpr (by simpa)
  unfold low
  omega

theorem upper_cap (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (e : A) :
    low (shift X P e) ≤ cap X P e ∧ cap X P e ≤ ⌈shift X P e⌉ ∧
    (shift X P e - (cap X P e : ℝ)) * I.d2 ≤
      if e ∈ mids X P then X.aggregate e-I.d3 else 0 := by
  have h := nonneg X P e
  have hh : low (shift X P e) ≤ ⌈shift X P e⌉ :=
    max_le (Int.ceil_nonneg h) (by omega)
  have hx : shift X P e * I.d2 = X.aggregate e + (I.d2-I.d3)*(P.flow e : ℝ) := by
    rw [shift,div_mul_cancel₀ _ I.d2_pos.ne']
  have hn : 0 ≤ if e ∈ mids X P then X.aggregate e - I.d3 else 0 := by
    split
    · exact sub_nonneg.mpr (mem_filter.mp ‹e ∈ mids X P›).2.2.1.le
    exact le_rfl
  have he := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Int.le_ceil (shift X P e))) I.d2_pos.le
  unfold cap
  split
  · rename_i hl
    have hle : low (shift X P e) ≤ 1 := by
      refine floor_bound (by decide) ?_
      rw [← mul_le_mul_iff_left₀ I.d2_pos,hx]
      rcases P.flow_eq_zero_or_one e with hp|hp <;> rw [hp] <;>
        push_cast <;> linarith [I.d3_pos,I.d2_pos]
    refine ⟨le_min hle hh,min_le_right _ _,?_⟩
    rcases le_total (1:ℤ) ⌈shift X P e⌉ with h1|h1
    · rw [min_eq_left h1,Int.cast_one,sub_mul,hx]
      rcases P.flow_eq_zero_or_one e with hp|hp
      · rw [hp,Int.cast_zero]
        linarith
      rw [hp,Int.cast_one]
      by_cases hm : I.d3 < X.aggregate e
      · rw [if_pos (show e ∈ mids X P from mem_filter.mpr ⟨mem_univ _,hp,hm,hl⟩)]
        linarith
      linarith
    rw [min_eq_right h1]
    exact he.trans hn
  exact ⟨hh,le_rfl,he.trans hn⟩

theorem entry (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (heq : I.d1 = I.d2) (e : A) :
    ((low (shift X P e) : ℝ) - shift X P e) * I.d2 ≤
      if e ∈ spare X P then -(I.d2-I.d3) else 0 := by
  split
  · rename_i hm
    obtain ⟨he,h1,h2⟩ := mem_filter.mp hm
    have hp := (P.flow_eq_one_iff_mem e).mpr (List.mem_toFinset.mp he)
    have hx : shift X P e * I.d2 = X.aggregate e + (I.d2-I.d3) := by
      rw [shift,hp,Int.cast_one,mul_one,div_mul_cancel₀ _ I.d2_pos.ne']
    rw [sub_mul,hx]
    suffices hh : (low (shift X P e) : ℝ) * I.d2 ≤ X.aggregate e by linarith
    have step (k : ℤ) (hk : 0 ≤ k) (hlo : (k:ℝ)*I.d2 ≤ X.aggregate e)
        (hu : X.aggregate e ≤ (k:ℝ)*I.d2 + I.d3) :
        (low (shift X P e) : ℝ) * I.d2 ≤ X.aggregate e := by
      have hs := floor_bound hk (z := shift X P e) (by
        rw [← mul_le_mul_iff_left₀ I.d2_pos,hx]
        linarith)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) I.d2_pos.le).trans hlo
    by_cases hlu : X.aggregate e ≤ I.d3
    · apply step 0 (by decide) <;> push_cast <;> linarith [(X.isFractional tail head).1 e]
    have hmid : I.d2 ≤ X.aggregate e :=
      le_of_not_gt fun hh => h1 ⟨lt_of_not_ge hlu,hh⟩
    by_cases hu : X.aggregate e ≤ I.d2+I.d3
    · apply step 1 (by decide) <;> push_cast <;> linarith
    have ht : 2*I.d2 ≤ X.aggregate e :=
      le_of_not_gt fun hh => h2 ⟨lt_of_not_ge hu,hh⟩
    have hb := Direct.total_bound X e
    rw [heq] at hb
    apply step 2 (by decide) <;> push_cast <;> linarith
  apply mul_nonpos_of_nonpos_of_nonneg _ I.d2_pos.le
  apply sub_nonpos.mpr
  unfold low
  push_cast
  exact max_le (nonneg X P e) (by linarith [Int.ceil_lt_add_one (shift X P e)])

theorem lower_safe {N : A → ℤ}
    (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hn : ∀ e, low (shift X P e) ≤ N e ∧ N e ≤ ⌈shift X P e⌉)
    (R : DirectedPath tail head I.source (I.terminal 2)) (hr : ∀ e, R.flow e ≤ N e) (e : A) :
    X.aggregate e + (I.d2-I.d3)*(R.flow e : ℝ) ≤ (N e : ℝ)*I.d2 + I.d2 := by
  have hl : ⌈shift X P e⌉ ≤ N e + 1 := by
    have := (hn e).1
    unfold low at this
    omega
  have hh := Int.ceil_le.mp hl
  rw [shift,div_le_iff₀ I.d2_pos] at hh
  push_cast at hh
  rcases R.flow_eq_zero_or_one e with h|h
  · rw [h,Int.cast_zero,mul_zero]
    linarith [mul_nonneg (sub_nonneg.mpr I.d3_le_d2)
      (show (0:ℝ) ≤ P.flow e by exact_mod_cast P.flow_nonneg e)]
  rw [h,Int.cast_one]
  by_cases hb : X.aggregate e ≤ I.d2+I.d3
  · have h1 : (1:ℝ) ≤ N e := by exact_mod_cast h ▸ hr e
    linarith [mul_le_mul_of_nonneg_right h1 I.d2_pos.le]
  have hs : Supported X.aggregate R := by
    intro a ha
    by_contra! hz
    have hh := (hr a).trans (hn a).2
    have h0 := (P.flow_eq_zero_or_one a).resolve_right fun h1 => (hp.1 a h1).not_ge hz
    simp [shift,ha,h0,hz.antisymm ((X.isFractional tail head).1 a)] at hh
  rw [hp.2 R hs e h (lt_of_not_ge hb).le,Int.cast_one] at hh
  linarith

theorem good_of_bounds (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (N : A → ℤ) (hn : ∀ e, low (shift X P e) ≤ N e ∧ N e ≤ cap X P e)
    (hd : ∀ v, div tail head N v = allBalance I.source I.terminal v) :
    ∃ p, FinalGood tail head X p := by
  obtain ⟨p,hr⟩ := three_paths I.dag I.terminal_ne_source
    (fun e => (le_max_left _ _).trans (hn e).1) hd
  have hs (a) : (p 2).flow a ≤ N a := by
    rw [← hr,pathLoad]
    exact le_add_of_nonneg_left (add_nonneg ((p 0).flow_nonneg a) ((p 1).flow_nonneg a))
  have hn' (a) : low (shift X P a) ≤ N a ∧ N a ≤ ⌈shift X P a⌉ :=
    ⟨(hn a).1,(hn a).2.trans (upper_cap X P a).2.1⟩
  refine ⟨p,fun a => ?_⟩
  have hl := lower_safe hp hn' (p 2) hs a
  have h1 : X.aggregate a < I.d2 → N a ≤ 1 := by
    intro h
    apply le_trans (hn a).2
    rw [cap,if_pos h]
    exact min_le_left _ _
  have h2 : X.aggregate a ≤ I.d2+I.d3 → N a ≤ 2 := by
    intro h
    apply le_trans (hn' a).2
    rw [Int.ceil_le,shift,div_le_iff₀ I.d2_pos]
    rcases P.flow_eq_zero_or_one a with hq|hq <;> rw [hq] <;> push_cast <;>
      linarith [I.d3_le_d2]
  have hx := (X.isFractional tail head).1 a
  rw [← hr,pathLoad] at hl h1 h2
  rw [abs_le,routingLoad,Fin.sum_univ_three]
  change -I.d1 ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ∧
    I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * ((p 2).flow a : ℝ) - _ ≤ _
  have := I.d3_le_d2
  have := I.d3_pos
  rcases (p 0).flow_eq_zero_or_one a with hp0|hp0 <;>
    rcases (p 1).flow_eq_zero_or_one a with hp1|hp1 <;>
    rcases (p 2).flow_eq_zero_or_one a with hp2|hp2 <;>
    norm_num [hp0,hp1,hp2] at hl h1 h2 ⊢ <;> grind

theorem forced_cut (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hbad : Fails X) :
    ∃ S : Finset V, I.d2 + (inCut tail head S ∩ spare X P).card * (I.d2-I.d3) ≤
      ∑ a ∈ outCut tail head S ∩ mids X P, (X.aggregate a-I.d3) := by
  by_contra! h
  let L (a : A) := low (shift X P a)
  have hb : ∑ v, allBalance I.source I.terminal v = 0 := by
    simp [allBalance,sum_add_distrib,sum_endpointBalance]
  have hc (S : Finset V) : ∑ v ∈ S, allBalance I.source I.terminal v ≤
      (∑ a ∈ outCut tail head S, cap X P a) - ∑ a ∈ inCut tail head S, L a := by
    have hl := sum_le_sum (s := inCut tail head S) fun a _ => entry X P he a
    have hu := sum_le_sum (s := outCut tail head S) fun a _ => (upper_cap X P a).2.2
    rw [← sum_mul,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,sum_const,
      nsmul_eq_mul,mul_neg] at hl
    rw [← sum_mul,sum_sub_distrib,← sum_filter,filter_mem_eq_inter] at hu
    have hadd := add_le_add hl hu
    rw [← add_mul] at hadd
    have hlt := (mul_lt_mul_iff_left₀ I.d2_pos).mp
      (hadd.trans_lt (lt_of_lt_of_eq (by linarith [h S] : _ < I.d2) (one_mul I.d2).symm))
    apply Int.lt_add_one_iff.mp
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    simp_rw [← balance X P he]
    rw [crossing_identity]
    unfold L
    linarith
  obtain ⟨N,hN,hd⟩ := boundedTransshipment_of_cut tail head (fun a => (upper_cap X P a).1) hb hc
  exact hbad (good_of_bounds he hp N hN hd)

noncomputable def active (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) := P.arcs.toFinset \ spare X P

omit [Fintype V] in
theorem mid_sub (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) : mids X P ⊆ active X P := by
  intro e he
  obtain ⟨_,h1,hb,hd⟩ := mem_filter.mp he
  exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((P.flow_eq_one_iff_mem e).mp h1),
    fun h => (mem_filter.mp h).2.1 ⟨hb,hd⟩⟩

omit [Fintype V] in
theorem crossing_bound (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (S : Finset V) :
    (outCut tail head S ∩ mids X P).card ≤ (inCut tail head S ∩ spare X P).card +
      (inCut tail head S ∩ active X P).card + 1 := by
  have hsub : outCut tail head S ∩ mids X P ⊆
      (outCut tail head S).filter fun a => P.flow a = 1 :=
    fun a ha => mem_filter.mpr ⟨(mem_inter.mp ha).1,(mem_filter.mp (mem_inter.mp ha).2).2.1⟩
  have heq : (inCut tail head S).filter (fun a => P.flow a = 1) =
      (inCut tail head S ∩ spare X P) ∪ (inCut tail head S ∩ active X P) := by
    ext a
    simp only [mem_union,mem_inter,mem_filter,active,mem_sdiff,List.mem_toFinset,
      ← P.flow_eq_one_iff_mem]
    have hh : a ∈ spare X P → P.flow a = 1 := fun ha =>
      (P.flow_eq_one_iff_mem _).mpr (List.mem_toFinset.mp (mem_filter.mp ha).1)
    tauto
  have hdis : Disjoint (inCut tail head S ∩ spare X P) (inCut tail head S ∩ active X P) :=
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_inter.mp ha).2
  have he (T : Finset A) : ∑ a ∈ T, P.flow a =
      ((T.filter fun a => P.flow a = 1).card : ℤ) := by
    rw [← nsmul_one,← sum_const,sum_filter]
    apply sum_congr rfl
    intro a _
    rcases P.flow_eq_zero_or_one a with h|h <;> simp [h]
  have h := crossing_identity tail head P.flow S
  simp_rw [P.div_flow] at h
  rw [sum_endpointBalance,he,he,heq,card_union_of_disjoint hdis] at h
  have := card_le_card hsub
  split_ifs at h <;> omega

theorem active_cut (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hbad : Fails X) :
    ∃ (S : Finset V) (m : ℕ), I.d2 < m * (I.d2-I.d3) ∧
      m ≤ (outCut tail head S ∩ mids X P).card ∧
      m ≤ (inCut tail head S ∩ active X P).card + 1 := by
  obtain ⟨S,hS⟩ := forced_cut he hp hbad
  let G := outCut tail head S ∩ mids X P
  let C := inCut tail head S ∩ spare X P
  have hz : 0 ≤ (C.card : ℝ) * (I.d2-I.d3) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr I.d3_le_d2)
  have hn : G.Nonempty := by
    by_contra h
    change I.d2 + (C.card : ℝ) * (I.d2-I.d3) ≤ ∑ a ∈ G, (X.aggregate a-I.d3) at hS
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hS
    linarith [I.d2_pos]
  have hi : I.d2 + (C.card : ℝ) * (I.d2-I.d3) < G.card * (I.d2-I.d3) := by
    apply lt_of_le_of_lt hS
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty hn
      (fun a ha => sub_lt_sub_right (mem_filter.mp (mem_inter.mp ha).2).2.2.2 _)
  have hlt : C.card ≤ G.card := by
    by_contra! h
    have hu : (G.card : ℝ) ≤ C.card := by exact_mod_cast h.le
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr I.d3_le_d2),I.d2_pos]
  refine ⟨S,G.card-C.card,?_,Nat.sub_le _ _,?_⟩
  · rw [Nat.cast_sub hlt,sub_mul]
    linarith
  unfold G C
  have hh := crossing_bound X P S
  omega

theorem active_bound (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hbad : Fails X) :
    ∃ m : ℕ, I.d2 < m * (I.d2-I.d3) ∧ 2*m-1 ≤ (active X P).card := by
  obtain ⟨S,m,hm,hg,ho⟩ := active_cut he hp hbad
  have hd : Disjoint (outCut tail head S ∩ mids X P) (inCut tail head S ∩ active X P) :=
    disjoint_left.mpr fun a ha hb =>
      (mem_filter.mp (mem_inter.mp hb).1).2.1 (mem_filter.mp (mem_inter.mp ha).1).2.1
  have hs : (outCut tail head S ∩ mids X P) ∪
      (inCut tail head S ∩ active X P) ⊆ active X P := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact mid_sub X P (mem_inter.mp h).2
    exact (mem_inter.mp h).2
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  exact ⟨m,hm,by omega⟩

theorem length (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hbad : Fails X) :
    8 ≤ P.arcs.length ∧ ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  obtain ⟨m,hm,hc⟩ := active_bound he hp hbad
  obtain ⟨n,hn,hs⟩ := spare_bound X P he hp.1 hbad
  have hh := lengths I.d3_pos I.d3_le_d2 hm hn
  have hc' : (active X P).card + (spare X P).card = P.arcs.length := by
    rw [active,spare,card_sdiff_add_card_eq_card (filter_subset _ _),
      List.toFinset_card_of_nodup P.arc_nodup]
  exact ⟨by omega,m,n,by omega,hm,hn⟩

theorem necessary (X : K3FractionalFlow tail head I) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 2 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp⟩ := thread (EqualTop.reduced X) rfl
  obtain ⟨h8,hc⟩ := length rfl hp bad
  obtain ⟨i,_,hi⟩ := LatePair.omitted (EqualTop.reduced X) rfl bad
  have hn : I.terminal i ∉ (I.source :: P.arcs.map head).toFinset :=
    fun hm => hi P (List.mem_toFinset.mp hm)
  have hl := Finset.card_le_univ (insert (I.terminal i) (I.source :: P.arcs.map head).toFinset)
  rw [card_insert_of_notMem hn,List.toFinset_card_of_nodup (show (I.source :: P.arcs.map head).Nodup from P.vertex_nodup),
    List.length_cons,List.length_map] at hl
  refine ⟨P,fun a ha => ?_,h8,hl,hc⟩
  have hh := hp.1 a ha
  rw [EqualTop.mass] at hh
  exact hh.trans_le (ForcedFull.mass_le X a)

open C1

/-- Necessary path in the original unsorted, unsplit question. -/
theorem long_path (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (bad : ¬ Good tail head s t d x) :
    ∃ σ : Equiv.Perm (Fin 3), Antitone (d ∘ σ) ∧
    ∃ P : DirectedPath tail head s (t (σ 2)),
      Supported x P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 2 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        d (σ 1) < m * (d (σ 1)-d (σ 2)) ∧ d (σ 1) < n * d (σ 2) := by
  have hf := (equationOne_iff ht hne).mp hx
  obtain ⟨σ,hs⟩ := exists_sort d
  let K : K3Instance tail head :=
    ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic tail head).mpr hac,fun i => hne (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp flow
  have h : Fails Y := by
    rintro ⟨r,hr⟩
    obtain ⟨p,hp⟩ := unpermute (d := d) σ r
    refine bad ⟨p,fun a => ?_⟩
    rw [hp,sorted_maximum hs,← hY]
    have hb : |routingLoad tail head (d ∘ σ) r a - Y.aggregate a| ≤ (d ∘ σ) 0 := hr a
    have := abs_le.mp hb
    constructor <;> linarith
  refine ⟨σ,hs,?_⟩
  rw [← hY]
  exact necessary Y h

theorem nine_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 9) : Good tail head s t d x := by
  by_contra bad
  obtain ⟨σ,_,P,_,h8,hl,_⟩ := long_path tail head s t d x hac ht hne hd hx bad
  omega

end Msverify.K3.MiddleCharge
