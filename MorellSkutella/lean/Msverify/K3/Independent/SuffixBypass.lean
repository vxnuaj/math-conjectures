/- A second vertex omitted by a path covering the large arcs. -/
import Msverify.K3.Independent.SuffixCap
import Msverify.K3.Independent.Ahead

namespace Msverify.K3.Independent.Suffix

open Finset Omit Frontier Detour Q2.Endpoint Cap

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ} {ρ : V → ℕ}
  {q : DirectedPath tail head s f} {k : A}

/-- In a trap for one count, pick the heavy path using k. It misses f
and retains each large guide arc after the trapped pair enters. -/
theorem stop (h : BluePrefix.Input tail head s u f x D b (D-b))
    (hr : ∀ i, ρ (tail i) < ρ (head i)) (hu : u ≠ s) (hf : f ≠ s)
    (huniq : ∀ w, ρ w = ρ f → w = f)
    (hq : Supported x q) {N : A → ℤ} (hc : BluePrefix.Count x D (D-b) u q N)
    (hn : BluePrefix.Trap tail head s u f x D N)
    (hk : D+b ≤ x k) (hfk : ρ f ≤ ρ (tail k)) :
    ∃ (e : A) (T : DirectedPath tail head s u),
      q.flow e = 1 ∧ ρ (head e) < ρ f ∧ Supported x T ∧ T.flow e = 1 ∧ T.flow k = 1 ∧
      f ∉ s :: T.arcs.map head ∧
      ∀ i, D+b ≤ x i → ρ (head e) ≤ ρ (tail i) → q.flow i = 1 → T.flow i = 1 := by
  have hg : IsRankedDAG tail head := ⟨ρ,hr⟩
  obtain ⟨S,e,_,_,hf',ho,he,hd,hx⟩ := hn
  have heS := (mem_filter.mp he).2.2
  have hl := (hc.rows e).2.1
  rw [hd,Int.cast_ofNat] at hl
  have hqe := (q.flow_eq_zero_or_one e).resolve_left fun h0 => by
    rw [h0,Int.cast_zero] at hl
    linarith
  have hef := (head_le hr q hqe).lt_of_ne fun heq => hf' ((huniq _ heq) ▸ heS)
  obtain ⟨P,Q,R,hw⟩ := RedPrefix.split_count hg hu hf (fun i => (hc.rows i).1) hc.bal
  have eqn i := (hw i).1
  have pp (i) : P.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := Q.flow_nonneg i
    have := R.flow_nonneg i
    omega
  have pq (i) : Q.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := P.flow_nonneg i
    have := R.flow_nonneg i
    omega
  have pr (i) : R.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := P.flow_nonneg i
    have := Q.flow_nonneg i
    omega
  have hout (i) (hi : R.flow i = 1) : head i ∉ S := by
    intro hv
    have hs : Supported (fun j => (N j : ℝ)) R :=
      fun j hj => by dsimp; exact_mod_cast pr j hj
    exact hf' (closed_suffix hg R hs (List.mem_cons_of_mem _ (List.mem_map_of_mem
      (f := head) ((R.flow_eq_one_iff_mem _).mp hi))) S
      (fun j hj => by simp [ho j hj]) hv)
  have re := (R.flow_eq_zero_or_one e).resolve_right fun h => hout e h heS
  have pe := (hw e).2 hd.ge
  have qe : Q.flow e = 1 := by
    have := eqn e
    omega
  have stays (T : DirectedPath tail head s u) (pt : ∀ i, T.flow i = 1 → 0 < N i)
      (te : T.flow e = 1) (i) (hi : T.flow i = 1) (hlt : ρ (head e) < ρ (head i)) :
      head i ∈ S := by
    have hcl : Closed tail head N Sᶜ := by
      intro j hj hh
      refine mem_compl.mpr fun htl => ?_
      have := ho j (mem_filter.mpr ⟨mem_univ _,htl,mem_compl.mp hh⟩)
      omega
    have hne : e ≠ i := fun heq => hlt.ne (congrArg (ρ ∘ head) heq)
    have hb := comparable_of_supported_path hg T
      (fun j hj => pt j ((T.flow_eq_one_iff_mem j).mpr hj))
      ((T.flow_eq_one_iff_mem e).mp te) ((T.flow_eq_one_iff_mem i).mp hi) hne
    have hbef := hb.resolve_right fun h => ((hr e).trans hlt).not_ge (rank_mono ρ hr h)
    by_contra hn
    exact mem_compl.mp (hcl.back hbef (hcl i (pt i hi) (mem_compl.mpr hn))) heS
  have both (i) (hx : D+b ≤ x i) (hle : ρ (head e) ≤ ρ (tail i)) (hqi : q.flow i = 1) :
      P.flow i = 1 ∧ Q.flow i = 1 := by
    have hni : 2 ≤ N i := by
      by_contra! hh
      have hh' : (N i : ℝ) ≤ 1 := by exact_mod_cast (show N i ≤ 1 by omega)
      have hrow := (hc.rows i).2.2
      rw [hqi,Int.cast_one] at hrow
      linarith [mul_le_mul_of_nonneg_right hh' h.pos.le]
    have pi := (hw i).2 hni
    have hs := stays P pp pe i pi (hle.trans_lt (hr i))
    have ri := (R.flow_eq_zero_or_one i).resolve_right fun h => hout i h hs
    have := eqn i
    have := Q.flow_le_one i
    exact ⟨pi,by omega⟩
  have hnk : 0 < N k := by
    by_contra! hh
    have hz := hh.antisymm (hc.rows k).1
    have hrow := (hc.rows k).2.2
    rw [hz,Int.cast_zero] at hrow
    have hqn : (0:ℝ) ≤ (q.flow k : ℝ) := by exact_mod_cast q.flow_nonneg k
    linarith [h.bp,mul_nonneg h.an hqn]
  have rk := (R.flow_eq_zero_or_one k).resolve_right fun h =>
    (hfk.trans_lt (hr k)).not_ge (head_le hr R h)
  have ck : P.flow k = 1 ∨ Q.flow k = 1 := by
    have := eqn k
    have := P.flow_le_one k
    have := Q.flow_le_one k
    omega
  have avoid (T : DirectedPath tail head s u) (pt : ∀ i, T.flow i = 1 → 0 < N i)
      (te : T.flow e = 1) : f ∉ s :: T.arcs.map head := by
    intro hv
    obtain ⟨i,hi,heq⟩ := List.mem_map.mp ((List.mem_cons.mp hv).resolve_left hf)
    have hl : ρ (head e) < ρ (head i) := heq.symm ▸ hef
    exact hf' (heq ▸ stays T pt te i ((T.flow_eq_one_iff_mem i).mpr hi) hl)
  rcases ck with pk|qk
  · exact ⟨e,P,hqe,hef,fun i hi => hc.support h hq i (pp i hi),pe,pk,avoid P pp pe,
      fun i hi hl hq => (both i hi hl hq).1⟩
  exact ⟨e,Q,hqe,hef,fun i hi => hc.support h hq i (pq i hi),qe,qk,avoid Q pq qe,
    fun i hi hl hq => (both i hi hl hq).2⟩

variable {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H g a : A} {P : DirectedPath tail head I.source (I.terminal 2)}

theorem feed_trap (h : Feed X C H g a)
    (hr : ∀ i, ρ (tail i) < ρ (head i))
    (r : DirectedPath tail head I.source (tail a)) (hs : Supported (cutback X C H g a) r)
    (ht : BluePrefix.Protects (cutback X C H g a) I.d2 I.d3 (I.d2-I.d3) r) :
    ∃ N, BluePrefix.Count (cutback X C H g a) I.d2 (I.d2-I.d3) (head H) r N ∧
      BluePrefix.Trap tail head I.source (head H) (tail a) (cutback X C H g a) I.d2 N := by
  have hz (p : DirectedPath tail head I.source (tail a)) : p.flow a = 0 :=
    (p.flow_eq_zero_or_one a).resolve_right fun h1 => (hr a).not_ge (head_le hr p h1)
  obtain ⟨N,rows,hbal,hcap⟩ := Cap.round h.input r.flow r.flow_nonneg r.div_flow rfl
    (hz r) (h.orig a) h.small
  have hc : BluePrefix.Count (cutback X C H g a) I.d2 (I.d2-I.d3) (head H) r N :=
    ⟨rows,hbal⟩
  refine ⟨N,hc,?_⟩
  by_contra hn
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  obtain ⟨P,Q,R,hp,hq,hr,hw⟩ :=
    (hc.exact h.input I.dag (h.ne hH) h.nonsource hs ht).mpr hn
  exact h.excludes P Q R.flow hp hq hr R.flow_nonneg R.div_flow (hz R)
    (by simpa [(hw a).1,hz R] using hcap) (fun i => (hw i).2)

omit [Fintype V] in
/-- Every tail of a used arc is visited. -/
theorem visited {t : V} (p : DirectedPath tail head s t) (ha : p.flow a = 1) :
    tail a ∈ s :: p.arcs.map head := by
  by_cases he : tail a = s
  · exact List.mem_cons.mpr (Or.inl he)
  have hle := single_le_sum (f := p.flow) (fun i _ => p.flow_nonneg i)
    (show a ∈ univ.filter (fun i => tail i = tail a) by simp)
  have hd := DirectedPath.div_flow tail head p (tail a)
  simp only [div,endpointBalance,if_neg he] at hd
  by_contra hn
  have hz : ∑ i ∈ univ.filter (fun i => head i = tail a), p.flow i = 0 := by
    refine sum_eq_zero (fun i hi => ?_)
    refine (p.flow_eq_zero_or_one i).resolve_right fun h1 => hn ?_
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,(p.flow_eq_one_iff_mem i).mp h1,(mem_filter.mp hi).2⟩)
  rw [hz] at hd
  split at hd <;> omega

/-- The initial part of P to any visited vertex, retaining arc identities. -/
theorem take_prefix {t w : V} (hr : ∀ i, ρ (tail i) < ρ (head i))
    (p : DirectedPath tail head s t) (hw : w ∈ s :: p.arcs.map head) (hs : w ≠ s) :
    ∃ r : DirectedPath tail head s w,
      ∀ i, r.flow i = if ρ (tail i) < ρ w then p.flow i else 0 := by
  obtain ⟨r,he⟩ := exists_directedPath_eq_integerUnitFlow tail head hs ⟨ρ,hr⟩
    (early tail (before ρ w) p.flow) (fun i => by unfold early; split; exact p.flow_nonneg i; rfl)
    (prefix_div hr p hw)
  exact ⟨r,fun i => by simp [← he,early,before]⟩

/-- If a new path misses w but reaches v through a later vertex z of the
old path, restore the old path from z. This loses neither omission. -/
theorem restore {t w v z : V} (hr : ∀ i, ρ (tail i) < ρ (head i))
    (p r : DirectedPath tail head s t) (ht : t ≠ s)
    (hp : z ∈ s :: p.arcs.map head) (hrz : z ∈ s :: r.arcs.map head)
    (hw : w ∉ s :: r.arcs.map head) (hv : v ∉ s :: p.arcs.map head)
    (hwz : ρ w < ρ z) (hzv : ρ z < ρ v) :
    ∃ q : DirectedPath tail head s t, w ∉ s :: q.arcs.map head ∧ v ∉ s :: q.arcs.map head ∧
      ∀ i, q.flow i = if ρ (tail i) < ρ z then r.flow i else p.flow i := by
  let Z := before ρ z
  let F i := early tail Z r.flow i + (p.flow i - early tail Z p.flow i)
  have eq (i) : F i = if ρ (tail i) < ρ z then r.flow i else p.flow i := by
    simp only [F,early,Z,before,mem_filter,mem_univ,true_and]
    split <;> ring
  have hd (y) : div tail head F y = endpointBalance s t 1 y := by
    have he : div tail head F y = div tail head (early tail Z r.flow) y +
        (div tail head p.flow y - div tail head (early tail Z p.flow) y) := by
      simp only [F,div,sum_add_distrib,sum_sub_distrib]
      ring
    rw [he,p.div_flow,show div tail head (early tail Z p.flow) y = _ from prefix_div hr p hp y,
      show div tail head (early tail Z r.flow) y = _ from prefix_div hr r hrz y]
    ring
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head ht ⟨ρ,hr⟩ F
    (fun i => by rw [eq]; split; exact r.flow_nonneg i; exact p.flow_nonneg i) hd
  have hflow (i) := (hq i).symm.trans (eq i)
  refine ⟨q,?_,?_,hflow⟩
  · intro hm
    apply hw
    rcases List.mem_cons.mp hm with h|h
    · exact List.mem_cons.mpr (Or.inl h)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have he := (q.flow_eq_one_iff_mem i).mpr hi
    rw [hflow,if_pos ((hr i).trans hwz)] at he
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
      ((r.flow_eq_one_iff_mem i).mp he))
  intro hm
  apply hv
  rcases List.mem_cons.mp hm with h|h
  · exact List.mem_cons.mpr (Or.inl h)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have he := (q.flow_eq_one_iff_mem i).mpr hi
  rw [hflow] at he
  split at he
  · exact ((apart hr r hrz he).elim hzv.not_ge (not_le.mpr ‹_›)).elim
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
    ((p.flow_eq_one_iff_mem i).mp he))

/-- Give the cutback input a guide to w by stopping P at w. -/
theorem feed_prepare (h : Feed X C H g a) (hp : Supported X.aggregate P)
    (hx : ∀ i, head i ∈ C → I.d2 + I.d3 ≤ X.aggregate i → P.flow i = 1)
    (hr : ∀ i, ρ (tail i) < ρ (head i))
    (ho : ∀ i ∈ C, ∀ j ∉ C, ρ i < ρ j)
    (hw : tail a ∈ I.source :: P.arcs.map head) :
    ∃ r : DirectedPath tail head I.source (tail a),
      Supported (cutback X C H g a) r ∧
      BluePrefix.Protects (cutback X C H g a) I.d2 I.d3 (I.d2-I.d3) r ∧
      ∀ i, r.flow i = if ρ (tail i) < ρ (tail a) then P.flow i else 0 := by
  obtain ⟨r,he⟩ := take_prefix hr P hw h.nonsource
  have hh (i) (hle : ρ (head i) ≤ ρ (tail a)) : head i ∈ C :=
    Classical.byContradiction fun hn => hle.not_gt (ho _ h.wc _ hn)
  refine ⟨r,?_,?_,he⟩
  · intro i hi
    have hle := head_le hr r hi
    have hc := hh i hle
    have hlt := (hr i).trans_le hle
    rw [he,if_pos hlt] at hi
    have hne : i ≠ a := fun h' => hlt.ne (congrArg (ρ ∘ tail) h')
    simpa [cutback,trim,h.init i hc,hc,hne] using hp i hi
  intro p _ i hi hxi
  have hle := head_le hr p hi
  have hpi := hx i (hh i hle) (hxi.le.trans (h.orig i))
  rw [he,if_pos ((hr i).trans_le hle),hpi,Int.cast_one]
  linarith

/-- Retain all large arcs already used, while missing the tail of a. -/
theorem feed_bypass (h : Feed X C H g a) (hp : Ahead X C H P)
    (hr : ∀ i, ρ (tail i) < ρ (head i))
    (ho : ∀ i ∈ C, ∀ j ∉ C, ρ i < ρ j)
    (hu : ∀ w, ρ w = ρ (tail a) → w = tail a)
    (hw : tail a ∈ I.source :: P.arcs.map head) :
    ∃ p : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate p ∧ tail a ∉ I.source :: p.arcs.map head ∧
      ∀ i, P.flow i = 1 → I.d2+I.d3 ≤ X.aggregate i → p.flow i = 1 := by
  obtain ⟨r,hs,ht,hrf⟩ := feed_prepare h hp.1 hp.2.2 hr ho hw
  obtain ⟨N,hc,htrap⟩ := feed_trap h hr r hs ht
  obtain ⟨k,hk,hak,hkx,hmin⟩ := Ahead.first_at h.toObstruction hp hr ho h.wc hw
  have hkeep (i) (hh : I.d2+I.d3 ≤ trim X C H g i) :
      I.d2+I.d3 ≤ cutback X C H g a i := by
    have hh' := hh.trans ((trim_le X C H g i).2.1.trans (trim_le X C H g i).2.2)
    have hia : i ≠ a := fun h' => h.small.not_ge (h' ▸ hh')
    have hig : i ≠ g := fun h' =>
      (h.gsmall.trans (lt_add_of_pos_right _ I.d3_pos)).not_ge (h' ▸ hh')
    rwa [Feed.same i hia hig]
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  obtain ⟨e,T,hre,he',hT,hTe,hTk,hTv,hboth⟩ :=
    stop h.input hr (h.ne hH) h.nonsource hu hs hc htrap (hkeep k hkx) hak
  have he : P.flow e = 1 := by rwa [hrf,if_pos ((hr e).trans he')] at hre
  obtain ⟨p,hv',hp'⟩ := segment hr P T he hTe hk hTk he' hak hTv (I.terminal_ne_source 2)
  refine ⟨p,?_,hv',?_⟩
  · intro i hi
    rw [hp'] at hi
    split at hi
    · exact (hT i hi).trans_le (h.orig i)
    exact hp.1 i hi
  intro i hpi hi
  rw [hp']
  split
  · rename_i hb
    by_cases hne : i = k
    · rwa [hne]
    have hlt : ρ (head i) ≤ ρ (tail k) :=
      (arranged hr P hpi hk hne).resolve_right (not_le.mpr hb.2)
    have hbefore : ρ (tail i) < ρ (tail a) :=
      lt_of_not_ge fun hn => (hr i).not_ge (hlt.trans (hmin i hpi hi hn))
    have hle := (apart hr P hw hpi).resolve_right hbefore.not_ge
    have hc : head i ∈ C := Classical.byContradiction fun hn => hle.not_gt (ho _ h.wc _ hn)
    apply hboth i (hkeep i ?_) hb.1
    · rw [hrf,if_pos hbefore,hpi]
    simpa [trim,hc,h.init i hc] using hi
  exact hpi

/-- Choose an earliest supported predecessor, breaking ties in its favour. -/
theorem earliest (h : Obstruction X C H g) (hp : Ahead X C H P)
    (hv : tail g ∉ I.source :: P.arcs.map head) :
    ∃ (a : A) (ρ : V → ℕ), Feed X C H g a ∧
      (∀ i, ρ (tail i) < ρ (head i)) ∧ (∀ i ∈ C, ∀ j ∉ C, ρ i < ρ j) ∧
      (∀ w, ρ w = ρ (tail a) → w = tail a) ∧
      ∀ i, head i = tail g → 0 < X.aggregate i → ρ (tail a) ≤ ρ (tail i) := by
  have hc := (mem_filter.mp h.crossing).2.1
  have hns : tail g ≠ I.source := fun he => hv (List.mem_cons.mpr (Or.inl he))
  have hnt (i) : I.terminal i ≠ tail g := fun he => h.dest i (he.symm ▸ hc)
  let U := univ.filter fun i => head i = tail g ∧ 0 < X.aggregate i
  have hn : U.Nonempty := by
    by_contra hn
    have hx : ∑ i ∈ inCut tail head {tail g}, X.aggregate i = 0 := by
      refine sum_eq_zero fun i hi => (not_lt.mp fun hxi => hn ?_).antisymm
        ((X.isFractional tail head).1 i)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp (mem_filter.mp hi).2.2,hxi⟩⟩
    have hg : g ∈ outCut tail head {tail g} := by
      have hne : head g ≠ tail g := fun he => (mem_filter.mp h.crossing).2.2 (he.symm ▸ hc)
      simp [outCut,hne]
    have hle := single_le_sum (f := X.aggregate) (fun i _ => (X.isFractional tail head).1 i) hg
    have he := X.aggregate_cut_identity {tail g}
    simp only [hx,mem_singleton,if_neg hns.symm,if_neg (hnt _)] at he
    linarith [h.positive]
  obtain ⟨r,hr,ho,_⟩ := ranked I.dag h.init (tail g)
  obtain ⟨a,ha,hmin⟩ := exists_min_image U (fun i => r (tail i)) hn
  obtain ⟨_,he,hp'⟩ := mem_filter.mp ha
  have hs : X.aggregate a < I.d2 + I.d3 := by
    by_contra! hh
    have hm := hp.2.2 a (he.symm ▸ hc) hh
    exact hv (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,(P.flow_eq_one_iff_mem a).mp hm,he⟩))
  let ρ (w : V) := 2*r w + if w = tail a then 0 else 1
  have inc (i j) (hl : r i < r j) : ρ i < ρ j := by
    unfold ρ
    split_ifs <;> omega
  refine ⟨a,ρ,⟨h,he,hp',hs⟩,fun i => inc _ _ (hr i),fun i hi j hj => inc _ _ (ho i hi j hj),
    ?_,?_⟩
  · intro w hw
    by_contra hne
    simp [ρ,hne] at hw
    omega
  intro i he hi
  have hl : r (tail a) ≤ r (tail i) := hmin i (mem_filter.mpr ⟨mem_univ _,he,hi⟩)
  simp [ρ]
  omega

theorem double_bypass_ahead (h : Obstruction X C H g) (hp : Ahead X C H P)
    (hv : tail g ∉ I.source :: P.arcs.map head) :
    ∃ p : DirectedPath tail head I.source (I.terminal 2), Ahead X C H p ∧
      (∀ i, P.flow i = 1 → I.d2+I.d3 ≤ X.aggregate i → p.flow i = 1) ∧
      tail g ∉ I.source :: p.arcs.map head ∧
      ∃ w ∈ C, w ≠ tail g ∧ w ∉ I.source :: p.arcs.map head := by
  by_cases hmem : ∀ w ∈ C, w ≠ tail g → w ∈ I.source :: P.arcs.map head
  · obtain ⟨a,ρ,ha,hr,ho,hu,hm⟩ := earliest h hp hv
    have hav : ρ (tail a) < ρ (tail g) := ha.edge ▸ hr a
    have hne : tail a ≠ tail g := fun he => hav.ne (congrArg ρ he)
    have hw := hmem _ ha.wc hne
    obtain ⟨p,sp,hwp,keep⟩ := feed_bypass ha hp hr ho hu hw
    have ahead (q : DirectedPath tail head I.source (I.terminal 2)) (sq : Supported X.aggregate q)
        (keep' : ∀ i, P.flow i = 1 → I.d2+I.d3 ≤ X.aggregate i → q.flow i = 1) :
        Ahead X C H q :=
      ⟨sq,keep' H hp.2.1 h.high.le,fun i hi hx => keep' i (hp.2.2 i hi hx) hx⟩
    by_cases hvp : tail g ∈ I.source :: p.arcs.map head
    · have hns : tail g ≠ I.source := fun he => hv (List.mem_cons.mpr (Or.inl he))
      obtain ⟨i,hi,he⟩ := List.mem_map.mp ((List.mem_cons.mp hvp).resolve_left hns)
      have hpi := (p.flow_eq_one_iff_mem i).mpr hi
      have hz := visited p hpi
      have hle := hm i he (sp i hpi)
      have hwz := hle.lt_of_ne fun heq => hwp ((hu _ heq.symm) ▸ hz)
      have hzv : ρ (tail i) < ρ (tail g) := he ▸ hr i
      have hc := h.init i (he.symm ▸ ha.vc)
      have hz' := hmem _ hc (fun h' => hzv.ne (congrArg ρ h'))
      obtain ⟨q,hwq,hvq,heq⟩ :=
        restore hr P p (I.terminal_ne_source 2) hz' hz hwp hv hwz hzv
      have sq : Supported X.aggregate q := by
        intro j hj
        rw [heq] at hj
        split at hj
        · exact sp j hj
        exact hp.1 j hj
      have hkeep (j) (hpj : P.flow j = 1) (hxj : I.d2+I.d3 ≤ X.aggregate j) :
          q.flow j = 1 := by
        rw [heq]
        split
        · exact keep j hpj hxj
        exact hpj
      exact ⟨q,ahead q sq hkeep,hkeep,hvq,tail a,ha.wc,hne,hwq⟩
    exact ⟨p,ahead p sp keep,keep,hvp,tail a,ha.wc,hne,hwp⟩
  push Not at hmem
  exact ⟨P,hp,fun _ hi _ => hi,hv,hmem⟩

theorem double_bypass (h : Obstruction X C H g) (hp : AllHigh X P)
    (hv : tail g ∉ I.source :: P.arcs.map head) :
    ∃ p, AllHigh X p ∧ tail g ∉ I.source :: p.arcs.map head ∧
      ∃ w ∈ C, w ≠ tail g ∧ w ∉ I.source :: p.arcs.map head := by
  obtain ⟨p,hp',keep,hv',hw⟩ := double_bypass_ahead h (hp.ahead h.toSplit) hv
  exact ⟨p,⟨hp'.1,fun i hi => keep i (hp.2 i hi) hi⟩,hv',hw⟩

end Msverify.K3.Independent.Suffix
