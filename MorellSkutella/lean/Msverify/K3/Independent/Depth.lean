/- Necessary path length for a tied three-demand failure. -/
import Msverify.K3.Independent.Suffix
import Msverify.K3.Independent.LatePair
import Msverify.K3.Live.EqualTop

namespace Msverify.K3.Depth

open Q2.JointFractional Independent.Suffix Omit Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}

def Fails (X : K3FractionalFlow tail head I) : Prop :=
  ¬ ∃ p, FinalGood tail head X p

theorem thread (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P := by
  have hn := (X.isFractional tail head).1
  apply covers I.dag (I.terminal_ne_source 2) hn _ (add_pos I.d2_pos I.d3_pos)
  intro S ho
  have hz := Finset.sum_eq_zero (s := outCut tail head S)
    fun e h => (not_lt.mp (ho e h)).antisymm (hn e)
  have hi := Finset.sum_nonneg (s := inCut tail head S) (fun e _ => hn e)
  have eq := X.aggregate_cut_identity S
  rw [hz,he] at eq
  constructor
  · intro hs
    by_contra ht
    rw [if_pos hs,if_neg ht] at eq
    split_ifs at eq <;> linarith [I.d2_pos,I.d3_pos]
  split_ifs at eq <;> linarith [I.d2_pos,I.d3_pos]

theorem Fails.high (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    ∃ e, P.flow e = 1 ∧ I.d2+I.d3 < X.aggregate e ∧ X.aggregate e < 2*I.d2 := by
  obtain ⟨N,hN⟩ := Direct.exists_rounded X
  obtain ⟨p,hn⟩ := hN.paths
  have hs : Supported X.aggregate (p 2) := by
    intro a ha
    by_contra h0
    have hz := (hN.thresholds a).2.2
      ((not_lt.mp h0).antisymm ((X.isFractional tail head).1 a))
    rw [← hn,pathLoad,ha] at hz
    have := (p 0).flow_nonneg a
    have := (p 1).flow_nonneg a
    omega
  have hf : ¬ ∀ a, Direct.Forbidden X N a → (p 2).flow a = 0 :=
    fun hh => h ⟨p,(hN.good_iff p hn).mpr hh⟩
  obtain ⟨a,hf,h0⟩ := not_forall.mp hf |>.imp fun _ => Classical.not_imp.mp
  have ha := ((p 2).flow_eq_zero_or_one a).resolve_left h0
  have hh := hN.band hf
  rw [he] at hh
  exact ⟨a,hp.2 (p 2) hs a ha hh.1.le,hh.1,by linarith [hh.2]⟩

/-- The label may be changed if all dangerous doubles are on the new path. -/
theorem good (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (g : Count X P) (R : DirectedPath tail head I.source (I.terminal 2))
    (hr : ∀ a, R.flow a ≤ g.value a)
    (hd : ∀ a, P.flow a = 1 → I.d3 < X.aggregate a → X.aggregate a < I.d2 →
      2 ≤ g.value a → R.flow a = 1) :
    ∃ p, FinalGood tail head X p := by
  have hs : Supported X.aggregate R := by
    intro a ha
    by_contra hx
    have hz := (not_lt.mp hx).antisymm ((X.isFractional tail head).1 a)
    have h0 := (P.flow_eq_zero_or_one a).resolve_right fun h1 => hx (hp.1 a h1)
    have := (hr a).trans (g.le_upper a)
    simp [shift,hz,h0,ha] at this
  obtain ⟨p,h2,hn⟩ := extend_third I.dag I.terminal_ne_source g.div_value R hr
  refine ⟨p,fun a => ?_⟩
  have hl := lower g a
  have hu := small g a
  have ht := Direct.total_bound X a
  have hx := (X.isFractional tail head).1 a
  have hh : R.flow a = 1 → I.d2+I.d3 < X.aggregate a → 2 ≤ g.value a :=
    fun h1 hbig => large g a (hp.2 R hs a h1 hbig.le) hbig
  have hc : X.aggregate a < I.d2 → g.value a ≤ 1 + R.flow a := by
    intro hm
    have hle := hu.2.1 (by linarith [I.d3_pos])
    by_cases h : 2 ≤ g.value a
    · have h1 := (P.flow_eq_zero_or_one a).resolve_left fun h0 => by
        have := hu.2.2 h0 hm.le
        omega
      have hb : I.d3 < X.aggregate a := lt_of_not_ge fun hb => by have := hu.1 hb; omega
      rw [hd a h1 hb hm h]
      omega
    have := R.flow_nonneg a
    omega
  rw [← hn,pathLoad] at hl hu hh hc
  rw [h2] at hl hu hh hc
  rw [abs_le,routingLoad,Fin.sum_univ_three,h2]
  change -I.d1 ≤ I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * (R.flow a : ℝ) - _ ∧
    I.d1 * ((p 0).flow a : ℝ) + I.d2 * ((p 1).flow a : ℝ) +
      I.d3 * (R.flow a : ℝ) - _ ≤ _
  have := I.d3_le_d2
  have := I.d3_pos
  rcases (p 0).flow_eq_zero_or_one a with h0|h0 <;>
    rcases (p 1).flow_eq_zero_or_one a with h1|h1 <;>
    rcases R.flow_eq_zero_or_one a with h2|h2 <;>
    norm_num [h0,h1,h2] at hl hu hh hc ⊢ <;> grind


noncomputable def mids (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) :=
  univ.filter fun e => P.flow e = 1 ∧ I.d3 < X.aggregate e ∧ X.aggregate e < I.d2

/-- Every rounded count must double some middle arc of the covering path. -/
theorem Fails.double (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) (g : Count X P) :
    ∃ a ∈ mids X P, 2 ≤ g.value a := by
  by_contra hn
  obtain ⟨p,hr⟩ := three_paths I.dag I.terminal_ne_source (nn g) g.div_value
  have hs (a) : (p 2).flow a ≤ g.value a := by
    rw [← hr,pathLoad]
    exact le_add_of_nonneg_left (add_nonneg ((p 0).flow_nonneg a) ((p 1).flow_nonneg a))
  exact h (good he hp g (p 2) hs (fun a h1 hl hu h2 =>
    (hn ⟨a,mem_filter.mpr ⟨mem_univ _,h1,hl,hu⟩,h2⟩).elim))

theorem Fails.mid_sum (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    I.d2 ≤ ∑ a ∈ mids X P, (X.aggregate a - I.d3) := by
  obtain ⟨p,hw⟩ := mixture X P he
  let m (g : Count X P) := ∑ a ∈ mids X P, ((g.value a : ℝ)-1)
  have avg : p.expectation m = (∑ a ∈ mids X P, (X.aggregate a-I.d3))/I.d2 := by
    unfold FiniteProbability.expectation m
    simp_rw [mul_sum]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro a ha
    have h1 := (mem_filter.mp ha).2.1
    simp only [mul_sub,mul_one,sum_sub_distrib,p.sum_weight]
    change p.expectation (fun g => (g.value a : ℝ)) - 1 = _
    rw [hw,shift,h1,Int.cast_one]
    field_simp [I.d2_pos.ne']
    ring
  obtain ⟨g,hg⟩ := (C1.Grid.bracket _ _ _ avg).1
  obtain ⟨e,he',hle⟩ := h.double he hp g
  have hnn (a) (ha : a ∈ mids X P) : 0 ≤ (g.value a : ℝ)-1 := by
    obtain ⟨_,h1,hl,_⟩ := mem_filter.mp ha
    have hlow : 1 ≤ g.value a := le_trans (by
      rw [Int.le_floor,shift,h1,le_div_iff₀ I.d2_pos]
      push_cast
      linarith) (g.lower_le a)
    exact sub_nonneg.mpr (by exact_mod_cast hlow)
  have h2 : (2:ℝ) ≤ (g.value e : ℝ) := by exact_mod_cast hle
  have h3 : (1:ℝ) ≤ m g :=
    le_trans (by linarith : (1:ℝ) ≤ (g.value e : ℝ)-1) (single_le_sum hnn he')
  simpa using (le_div_iff₀ I.d2_pos).mp (h3.trans hg)

theorem Fails.thin_sum (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    I.d2 ≤ ∑ a ∈ gaps X P univ, (I.d3-X.aggregate a) := by
  by_contra! hl
  obtain ⟨g,hg⟩ := cover X P he univ hl
  exact h (good he hp g P (fun a => hg a (mem_univ a)) (fun _ h1 _ _ _ => h1))

theorem Fails.sizes (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    I.d2 < (mids X P).card * (I.d2-I.d3) ∧ I.d2 < (gaps X P univ).card * I.d3 := by
  have hm := h.mid_sum he hp
  have ht := h.thin_sum he hp
  have hne : (mids X P).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at hm
    exact I.d2_pos.not_ge hm
  have hne' : (gaps X P univ).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at ht
    exact I.d2_pos.not_ge ht
  constructor
  · apply lt_of_le_of_lt hm
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_lt_sum_of_nonempty hne (fun a ha =>
      sub_lt_sub_right (mem_filter.mp ha).2.2.2 _)
  apply lt_of_le_of_lt ht
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_lt_sum_of_nonempty hne' (fun a ha =>
    sub_lt_self _ (hp.1 a (mem_filter.mp ha).2.1))


theorem lengths {D b : ℝ} (hb : 0 < b) (hD : b ≤ D) {m n : ℕ}
    (hm : D < (m : ℝ) * (D-b)) (hn : D < (n : ℝ) * b) :
    2 ≤ m ∧ 2 ≤ n ∧ 5 ≤ m+n := by
  have hm2 : 2 ≤ m := by
    by_contra! h
    have hu : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hD)]
  have hn2 : 2 ≤ n := by
    by_contra! h
    have hu : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_right hu hb.le]
  refine ⟨hm2,hn2,?_⟩
  by_contra! h
  rw [show m = 2 by omega] at hm
  rw [show n = 2 by omega] at hn
  push_cast at hm hn
  linarith

theorem Fails.length (h : Fails X) (he : I.d1 = I.d2)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    6 ≤ P.arcs.length ∧ (mids X P).card + (gaps X P univ).card + 1 ≤ P.arcs.length := by
  have hd : Disjoint (mids X P) (gaps X P univ) := by
    refine disjoint_left.mpr fun a hm hg => ?_
    exact (mem_filter.mp hm).2.2.1.not_ge (mem_filter.mp hg).2.2.le
  obtain ⟨a,ha,hh,_⟩ := h.high he hp
  have hne : a ∉ mids X P ∪ gaps X P univ := by
    rw [mem_union]
    rintro (hm|ht)
    · linarith [(mem_filter.mp hm).2.2.2,I.d3_pos]
    · linarith [(mem_filter.mp ht).2.2,I.d2_pos]
  have hsub : insert a (mids X P ∪ gaps X P univ) ⊆ P.arcs.toFinset := by
    intro e he'
    rw [List.mem_toFinset,← P.flow_eq_one_iff_mem]
    rcases mem_insert.mp he' with rfl|hm
    · exact ha
    rcases mem_union.mp hm with hn|hn <;> exact (mem_filter.mp hn).2.1
  have hc := card_le_card hsub
  rw [card_insert_of_notMem hne,card_union_of_disjoint hd,
    List.toFinset_card_of_nodup P.arc_nodup] at hc
  obtain ⟨hm,hn⟩ := h.sizes he hp
  have := (lengths I.d3_pos I.d3_le_d2 hm hn).2.2
  exact ⟨by omega,hc⟩

theorem necessary (X : K3FractionalFlow tail head I) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 6 ≤ P.arcs.length ∧ P.arcs.length + 2 ≤ Fintype.card V ∧
      ∃ m n : ℕ, m+n+1 ≤ P.arcs.length ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp⟩ := thread (EqualTop.reduced X) rfl
  obtain ⟨h6,hc⟩ := bad.length rfl hp
  obtain ⟨i,_,hi⟩ := LatePair.omitted (EqualTop.reduced X) rfl bad
  have hn : I.terminal i ∉ (I.source :: P.arcs.map head).toFinset :=
    fun hm => hi P (List.mem_toFinset.mp hm)
  have hl := Finset.card_le_univ (insert (I.terminal i) (I.source :: P.arcs.map head).toFinset)
  rw [card_insert_of_notMem hn,List.toFinset_card_of_nodup (show (I.source :: P.arcs.map head).Nodup from P.vertex_nodup),
    List.length_cons,List.length_map] at hl
  refine ⟨P,fun a ha => ?_,h6,hl,_,_,hc,bad.sizes rfl hp⟩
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
      Supported x P ∧ 6 ≤ P.arcs.length ∧ P.arcs.length + 2 ≤ Fintype.card V ∧
      ∃ m n : ℕ, m+n+1 ≤ P.arcs.length ∧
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

theorem seven_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 7) : Good tail head s t d x := by
  by_contra bad
  obtain ⟨σ,_,P,_,h6,hl,_⟩ := long_path tail head s t d x hac ht hne hd hx bad
  omega

end Msverify.K3.Depth
