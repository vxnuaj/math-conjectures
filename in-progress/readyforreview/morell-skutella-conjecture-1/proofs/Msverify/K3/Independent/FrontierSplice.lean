/- Prefix restriction, the selected outlet and splicing by unit flow. -/
import Msverify.K3.Independent.Frontier
import Msverify.K3.Independent.RedPrefix

namespace Msverify.K3.Frontier

open Q2.JointFractional Direct Omit

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H : A}

/-- Keep the crossings together with the part before the cut. -/
def early {M : Type*} [Zero M] (tail : A → V) (C : Finset V) (x : A → M) (a : A) :=
  if tail a ∈ C then x a else 0

omit [Fintype V] [DecidableEq A] in
theorem early_sum {M : Type*} [AddCommGroup M]
    (init : ∀ a, head a ∈ C → tail a ∈ C) (x : A → M) (S : Finset V) :
    ∑ v ∈ S, div tail head (early tail C x) v =
      (∑ v ∈ S ∩ C, div tail head x v) -
      ∑ a ∈ outCut tail head C, (if head a ∈ S then x a else 0) := by
  unfold div
  simp only [Finset.sum_sub_distrib,Finset.sum_fiberwise_eq_sum_filter]
  simp only [outCut,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have := init a
  simp only [Finset.mem_inter,early]
  by_cases ht : tail a ∈ C <;> by_cases hh : head a ∈ C <;> simp [ht,hh] at *

theorem Split.total (h : Split X C H) :
    ∑ a ∈ outCut tail head C, X.aggregate a = 2 * I.d2 + I.d3 := by
  have hi : inCut tail head C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨_,hn,hm⟩ := Finset.mem_filter.mp ha
    exact hn (h.init a hm)
  have eq := X.aggregate_cut_identity C
  rw [hi,Finset.sum_empty,if_pos h.src,if_neg (h.dest 0),if_neg (h.dest 1),
    if_neg (h.dest 2),h.tied] at eq
  linarith

/-- Residual crossing weights after reserving D+b at H. -/
noncomputable def rem (X : K3FractionalFlow tail head I) (H a : A) : ℝ :=
  X.aggregate a - if a = H then I.d2 + I.d3 else 0

omit [Fintype V] in
theorem Split.residual (h : Split X C H) {a : A} (ha : 0 < X.aggregate a) :
    0 < rem X H a := by
  unfold rem
  split
  · subst a
    exact sub_pos.mpr h.high
  simpa

theorem Split.input (h : Split X C H) {a : A}
    (ha : a ∈ outCut tail head C) (hp : 0 < X.aggregate a) :
    RedPrefix.Input tail head I.source (head H) (head a)
      (early tail C X.aggregate) I.d2 I.d3 := by
  refine ⟨fun e => by unfold early; split; exact (X.isFractional tail head).1 e; exact le_rfl,
    I.d3_pos,I.d3_le_d2,fun S => ?_⟩
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hn (e : A) : 0 ≤ rem X H e := by
    unfold rem
    split
    · subst e
      linarith [h.high]
    rw [sub_zero]
    exact (X.isFractional tail head).1 e
  have he : ∑ e ∈ outCut tail head C, rem X H e = I.d2 := by
    simp only [rem,Finset.sum_sub_distrib,Finset.sum_ite_eq',h.total,if_pos hH]
    ring
  let m (e : A) := if head e ∈ S then rem X H e else 0
  have hle (e) (_ : e ∈ outCut tail head C) : m e ≤ rem X H e := by
    unfold m
    split <;> first | exact le_rfl | exact hn e
  refine ⟨∑ e ∈ outCut tail head C, m e,Finset.sum_nonneg (fun e _ => ?_),
    (Finset.sum_le_sum hle).trans he.le,fun hne => ?_,?_⟩
  · unfold m
    split <;> first | exact le_rfl | exact hn e
  · rw [← he]
    exact Finset.sum_lt_sum hle ⟨a,ha,by simpa [m,hne] using h.residual hp⟩
  rw [early_sum h.init,crossing_identity,X.aggregate_cut_identity]
  have ht (i) : I.terminal i ∉ S ∩ C := by simp [h.dest i]
  have hs : I.source ∈ S ∩ C ↔ I.source ∈ S := by simp [h.src]
  have hm : ∑ e ∈ outCut tail head C, m e =
      (∑ e ∈ outCut tail head C, (if head e ∈ S then X.aggregate e else 0)) -
      (if head H ∈ S then I.d2+I.d3 else 0) := by
    have eq (e) : m e = (if head e ∈ S then X.aggregate e else 0) -
        (if e = H then (if head H ∈ S then I.d2 + I.d3 else 0) else 0) := by
      by_cases hh : e = H
      · subst e
        simp [m,rem]
        split <;> ring
      simp [m,rem,hh]
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos hH]
  rw [if_neg (ht 0),if_neg (ht 1),if_neg (ht 2),h.tied,hm,if_congr hs rfl rfl]
  split_ifs <;> ring


variable {s t : V} {a : A}

omit [Fintype V] in
theorem path_sum (init : ∀ e, head e ∈ C → tail e ∈ C) (hs : s ∈ C) (ht : t ∉ C)
    (p : DirectedPath tail head s t) : ∑ e ∈ outCut tail head C, p.flow e = 1 := by
  have hi : inCut tail head C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,hn,hm⟩ := Finset.mem_filter.mp he
    exact hn (init e hm)
  have eq := crossing_identity tail head p.flow C
  simp_rw [p.div_flow] at eq
  rw [sum_endpointBalance,if_pos hs,if_neg ht,hi,Finset.sum_empty] at eq
  omega

omit [Fintype V] in
theorem path_exit (init : ∀ e, head e ∈ C → tail e ∈ C) (hs : s ∈ C) (ht : t ∉ C)
    (p : DirectedPath tail head s t) :
    ∃ e ∈ outCut tail head C, p.flow e = 1 := by
  by_contra hno
  have h0 : ∑ e ∈ outCut tail head C, p.flow e = 0 :=
    Finset.sum_eq_zero fun e he => (p.flow_eq_zero_or_one e).resolve_right
      fun hh => hno ⟨e,he,hh⟩
  have := path_sum init hs ht p
  omega

omit [Fintype V] in
theorem early_path (init : ∀ e, head e ∈ C → tail e ∈ C) (hs : s ∈ C) (ht : t ∉ C)
    (p : DirectedPath tail head s t) (ha : a ∈ outCut tail head C) (hp : p.flow a = 1)
    (v : V) :
    div tail head (early tail C p.flow) v = endpointBalance s (head a) 1 v := by
  have he := early_sum init p.flow {v}
  simp_rw [p.div_flow] at he
  rw [Finset.sum_singleton,sum_endpointBalance,Finset.sum_eq_single_of_mem a ha,hp] at he
  · simpa [hs,ht,endpointBalance,eq_comm] using he
  intro e he' hne
  suffices hz : p.flow e = 0 by simp [hz]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := p.flow)
    (show ({e,a} : Finset A) ⊆ outCut tail head C from
      Finset.insert_subset he' (Finset.singleton_subset_iff.mpr ha))
    (fun e _ _ => p.flow_nonneg e)
  rw [Finset.sum_pair hne,hp,path_sum init hs ht p] at hh
  have := p.flow_nonneg e
  omega

/-- Replacing the prefix through the crossing arc only requires matching its
head. The replacement itself may cross on a different parallel arc. -/
theorem splice (hg : IsRankedDAG tail head) (init : ∀ e, head e ∈ C → tail e ∈ C)
    (hs : s ∈ C) (ht : t ∉ C) (p : DirectedPath tail head s t)
    (ha : a ∈ outCut tail head C) (hp : p.flow a = 1)
    (q : DirectedPath tail head s (head a)) {x : A → ℝ} (hq : Supported (early tail C x) q) :
    ∃ r : DirectedPath tail head s t,
      ∀ e, r.flow e = if tail e ∈ C then q.flow e else p.flow e := by
  let g (e : A) := q.flow e + (p.flow e - early tail C p.flow e)
  have he (e) : g e = if tail e ∈ C then q.flow e else p.flow e := by
    by_cases hn : tail e ∈ C
    · simp [g,early,hn]
    have hq0 := (q.flow_eq_zero_or_one e).resolve_right fun h1 => by
      have := hq e h1
      simp [early,hn] at this
    simp [g,early,hn,hq0]
  have hd (v) : div tail head g v = endpointBalance s t 1 v := by
    have hh : div tail head g v = div tail head q.flow v +
        (div tail head p.flow v - div tail head (early tail C p.flow) v) := by
      simp only [div,g,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      ring
    rw [hh,p.div_flow,q.div_flow,early_path init hs ht p ha hp]
    ring
  have hne : t ≠ s := by rintro rfl; contradiction
  obtain ⟨r,hr⟩ := exists_directedPath_eq_integerUnitFlow tail head hne hg g
    (fun e => by rw [he]; split; exact q.flow_nonneg e; exact p.flow_nonneg e) hd
  exact ⟨r,fun e => (hr e).symm.trans (he e)⟩


/-- Fit three prefix paths to three given crossing arcs. -/
theorem Split.join (h : Split X C H)
    (p : Routing tail head I.source I.terminal) (hl : Late X C p)
    {e f g : A} (he : e ∈ outCut tail head C) (hf : f ∈ outCut tail head C)
    (hg : g ∈ outCut tail head C) (pe : (p 0).flow e = 1)
    (pf : (p 1).flow f = 1) (pg : (p 2).flow g = 1)
    (P : DirectedPath tail head I.source (head e))
    (Q : DirectedPath tail head I.source (head f))
    (R : DirectedPath tail head I.source (head g))
    (hP : Supported (early tail C X.aggregate) P)
    (hQ : Supported (early tail C X.aggregate) Q)
    (hR : Supported (early tail C X.aggregate) R)
    (hb : ∀ a, |I.d2*(P.flow a : ℝ) + I.d2*(Q.flow a : ℝ) + I.d3*(R.flow a : ℝ)
        - early tail C X.aggregate a| ≤ I.d2) :
    ∃ r, FinalGood tail head X r := by
  obtain ⟨L,hL⟩ := splice I.dag h.init h.src (h.dest 0) (p 0) he pe P hP
  obtain ⟨M,hM⟩ := splice I.dag h.init h.src (h.dest 1) (p 1) hf pf Q hQ
  obtain ⟨N,hN⟩ := splice I.dag h.init h.src (h.dest 2) (p 2) hg pg R hR
  refine ⟨triple (t := I.terminal) L M N,fun a => ?_⟩
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1*(L.flow a : ℝ) + I.d2*(M.flow a : ℝ) + I.d3*(N.flow a : ℝ)
    - X.aggregate a| ≤ I.d1
  rw [hL,hM,hN]
  by_cases ha : tail a ∈ C
  · rw [if_pos ha,if_pos ha,if_pos ha,h.tied]
    simpa only [early,if_pos ha] using hb a
  rw [if_neg ha,if_neg ha,if_neg ha]
  specialize hl a ha
  rw [routingLoad,Fin.sum_univ_three] at hl
  exact hl

/-- Any selected crossing has positive fractional load. -/
def Cross (X : K3FractionalFlow tail head I) (C : Finset V)
    (p : Routing tail head I.source I.terminal) : Prop :=
  ∀ i, ∀ a ∈ outCut tail head C, (p i).flow a = 1 → 0 < X.aggregate a

omit [Fintype V] in
theorem Split.cross (h : Split X C H) (p : Routing tail head I.source I.terminal)
    (hc : ∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉) :
    Cross X C p := by
  intro i e he hp
  by_contra hn
  have hh := (hc e (Finset.mem_filter.mp he).2.2).2
  have hz := le_antisymm (not_lt.mp hn) ((X.isFractional tail head).1 e)
  simp only [z,ForcedFull.mass,h.tied,sub_self,zero_mul,hz,zero_div,
    Int.ceil_zero,pathLoad] at hh
  have := (p 0).flow_nonneg e
  have := (p 1).flow_nonneg e
  have := (p 2).flow_nonneg e
  fin_cases i <;> simp at hp <;> omega

omit [Fintype V] [DecidableEq A] in
theorem Split.ne (h : Split X C H) {a : A} (ha : a ∈ outCut tail head C) :
    head a ≠ I.source := by
  intro eq
  exact (Finset.mem_filter.mp ha).2.2 (eq.symm ▸ h.src)

/-- The light label and at least one heavy label use the large arc.
No count restriction beyond positive crossings is needed here. -/
theorem Split.red (h : Split X C H) (p : Routing tail head I.source I.terminal)
    (hl : Late X C p) (hc : Cross X C p)
    (h2 : (p 2).flow H = 1) (hb : (p 0).flow H = 1 ∨ (p 1).flow H = 1) :
    ∃ r, FinalGood tail head X r := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  rcases hb with h0|h1
  · obtain ⟨e,he,pe⟩ := path_exit h.init h.src (h.dest 1) (p 1)
    obtain ⟨P,Q,R,hP,hQ,hR,hr⟩ :=
      (h.input he (hc 1 e he pe)).route I.dag (h.ne hH) (h.ne he)
    refine h.join p hl hH he hH h0 pe h2 Q R P hQ hR hP (fun a => ?_)
    specialize hr a
    dsimp only at hr
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨e,he,pe⟩ := path_exit h.init h.src (h.dest 0) (p 0)
  obtain ⟨P,Q,R,hP,hQ,hR,hr⟩ :=
    (h.input he (hc 0 e he pe)).route I.dag (h.ne hH) (h.ne he)
  refine h.join p hl he hH hH pe h1 h2 R Q P hR hQ hP (fun a => ?_)
  specialize hr a
  dsimp only at hr
  rw [abs_le]
  constructor <;> linarith


/-- Both heavy paths go to u. The light path goes to f. -/
def Blue (tail head : A → V) (s u f : V) (x : A → ℝ) (D b : ℝ) : Prop :=
  ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
    Supported x P ∧ Supported x Q ∧ Supported x R ∧
    ∀ e, |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D

theorem same_exit {x : A → ℝ} {D b : ℝ} {u : V}
    (h : RedPrefix.Input tail head s u u x D b) (hg : IsRankedDAG tail head) (hu : u ≠ s) :
    Blue tail head s u u x D b := by
  obtain ⟨P,Q,R,hP,hQ,hR,hr⟩ := h.route hg hu hu
  refine ⟨Q,R,P,hQ,hR,hP,fun e => ?_⟩
  specialize hr e
  dsimp only at hr
  rw [abs_le]
  constructor <;> linarith

/-- Necessary conditions for a tied instance to fail. The same cut and H must
defeat both ways of choosing the light label. -/
structure Obstruction (X : K3FractionalFlow tail head I) (C : Finset V) (H a : A)
    : Prop extends Split X C H where
  crossing : a ∈ outCut tail head C
  positive : 0 < X.aggregate a
  distinct : head a ≠ head H
  noBlue : ¬ Blue tail head I.source (head H) (head a) (early tail C X.aggregate) I.d2 I.d3
  blueSuffix : ∃ p : Routing tail head I.source I.terminal, Late X C p ∧ Cross X C p ∧
    (p 0).flow H = 1 ∧ (p 1).flow H = 1 ∧ (p 2).flow a = 1
  noRed : ∀ p : Routing tail head I.source I.terminal, Late X C p → Cross X C p →
    (p 2).flow H = 1 → ¬ ((p 0).flow H = 1 ∨ (p 1).flow H = 1)

theorem necessary (X : K3FractionalFlow tail head I) (ht : I.d1 = I.d2)
    (bad : ¬ ∃ p, FinalGood tail head X p) : ∃ C H a, Obstruction X C H a := by
  obtain ⟨C,H,h,hL⟩ := (select X ht).resolve_left bad
  have hn (p) (hl : Late X C p) (hc : Cross X C p) (hp : (p 2).flow H = 1) :
      ¬ ((p 0).flow H = 1 ∨ (p 1).flow H = 1) :=
    fun hh => bad (h.red p hl hc hp hh)
  obtain ⟨p,h2,hc⟩ := h.round
  have hl := hL p hc
  have hp := h.cross p hc
  have hh : (p 0).flow H = 1 ∧ (p 1).flow H = 1 := by
    have := hn p hl hp
    have := (p 0).flow_eq_zero_or_one H
    have := (p 1).flow_eq_zero_or_one H
    have := (p 2).flow_eq_zero_or_one H
    unfold pathLoad at h2
    omega
  obtain ⟨a,ha,he⟩ := path_exit h.init h.src (h.dest 2) (p 2)
  have pos := hp 2 a ha he
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have noBlue : ¬ Blue tail head I.source (head H) (head a) (early tail C X.aggregate)
      I.d2 I.d3 := by
    rintro ⟨P,Q,R,hP,hQ,hR,hb⟩
    exact bad (h.join p hl hH hH ha hh.1 hh.2 he P Q R hP hQ hR hb)
  refine ⟨C,H,a,h,ha,pos,?_,noBlue,⟨p,hl,hp,hh.1,hh.2,he⟩,hn⟩
  intro heq
  apply noBlue
  rw [heq]
  exact same_exit (h.input hH (by linarith [h.high,I.d2_pos,I.d3_pos])) I.dag (h.ne hH)

end Msverify.K3.Frontier
