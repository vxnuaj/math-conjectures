import Msverify.K3.Independent.ForwardGraph
import Msverify.K3.Independent.PrefixHigh

/-! An internal middle arc before an eligible large crossing. -/

namespace Msverify.K3.ForwardOrder

open Finset Forward Packets Omit Detour Frontier

variable {V A Ω : Type*} [Fintype V] [Fintype A] [Fintype Ω] [DecidableEq V] [DecidableEq A]
  [DecidableEq Ω] {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {W : Data X Ω}
  {C : Finset V} {T : Finset A} {H g e M : A} {ρ : V → ℕ} {i j k i' : Ω}

/-- On unprocessed arcs the selected path still follows its reference. -/
private def Active (W : Data X Ω) (T : Finset A) {i : Ω} (p : Route W i) : Prop :=
  Supported X.aggregate p ∧ Matches W T p

private def Prefix (W : Data X Ω) (T : Finset A) (i j k : Ω) : Prop :=
  ∃ (l : Route W i) (r : Route W j) (z : Route W k),
    Active W T l ∧ Active W T r ∧ Active W T z ∧
    ∀ a ∈ T, |I.d2 * (l.flow a : ℝ) + I.d2 * (r.flow a : ℝ) +
      I.d3 * (z.flow a : ℝ) - X.aggregate a| ≤ I.d2

omit [DecidableEq Ω] [Fintype V] in
private theorem reference (W : Data X Ω) (i : Ω) : Supported X.aggregate (W.path i) := by
  intro a ha
  rw [← W.event_sum a]
  exact (W.positive i).trans_le (single_le_sum (f := W.value)
    (fun i _ => (W.positive i).le) (mem_filter.mpr ⟨mem_univ _,ha⟩))

/- Test arcs in head order, so every crossing is untested when the internal
arcs have been processed. Keep support as well as untested agreement. -/
omit [DecidableEq Ω] in
private theorem next_path (hr : ∀ a, ρ (tail a) < ρ (head a))
    (past : ∀ a ∈ T, ρ (head a) ≤ ρ (head e))
    (future : ∀ a ∉ T, ρ (head e) ≤ ρ (head a))
    (hne : e ∉ T) (hx : Exchange (W.event e) i i') {q : Route W i} (h : Active W T q) :
    ∃ r : Route W i', Active W (insert e T) r ∧ ∀ a ∈ insert e T, r.flow a = q.flow a := by
  rcases hx with rfl|⟨hi,hi'⟩
  · exact ⟨q,⟨h.1,fun a ha => h.2 a (fun hm => ha (mem_insert_of_mem hm))⟩,fun _ _ => rfl⟩
  have hq : q.flow e = 1 := (h.2 e hne).trans (mem_filter.mp hi).2
  have hw : (W.path i').flow e = 1 := (mem_filter.mp hi').2
  obtain ⟨r,he⟩ := change hr (W.path i') q hw hq (I.terminal_ne_source _)
  refine ⟨r,⟨fun a ha => ?_,fun a ha => ?_⟩,fun a ha => ?_⟩
  · rw [he] at ha
    split at ha
    · exact h.1 a ha
    exact reference W i' a ha
  · rw [he]
    split
    · rename_i hl
      have hne' : e ≠ a := fun hn => ha (mem_insert.mpr (Or.inl hn.symm))
      have hz {t} (p : DirectedPath tail head I.source t) (hp : p.flow e = 1) :
          p.flow a = 0 := by
        refine (p.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
        rcases arranged hr p hp h1 hne' with h'|h'
        · exact hl.not_ge h'
        exact ((hr e).trans_le (future a (fun hm => ha (mem_insert_of_mem hm)))).not_ge h'
      rw [hz q hq,hz (W.path i') hw]
    rfl
  have hh : ρ (head a) ≤ ρ (head e) := by
    rcases mem_insert.mp ha with rfl|hm
    · exact le_rfl
    exact past _ hm
  rw [he,if_pos ((hr a).trans_le hh)]

private theorem ready (W : Data X Ω) (tied : I.d1 = I.d2)
    (hr : ∀ a, ρ (tail a) < ρ (head a)) (T : Finset A)
    (order : ∀ a ∈ T, ∀ e ∉ T, ρ (head a) ≤ ρ (head e))
    (skip : ∀ a ∈ T, X.aggregate a ≤ I.d2 ∨ I.d2+I.d3 ≤ X.aggregate a) :
    Ready W.value I.d2 I.d3 (Prefix W T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact Forward.initial _ _ _ (fun i j k => ⟨W.path i,W.path j,W.path k,
        ⟨reference W i,fun _ _ => rfl⟩,⟨reference W j,fun _ _ => rfl⟩,
        ⟨reference W k,fun _ _ => rfl⟩,by simp⟩)
    obtain ⟨e,he,hmax⟩ := exists_max_image T (fun a => ρ (head a)) h
    have hb (a) (ha : a ∈ T.erase e) : ρ (head a) ≤ ρ (head e) :=
      hmax a (mem_erase.mp ha).2
    have ha (a) (ha : a ∉ T.erase e) : ρ (head e) ≤ ρ (head a) := by
      by_cases heq : a = e
      · rw [heq]
      exact order e he a (fun hm => ha (mem_erase.mpr ⟨heq,hm⟩))
    have pr := ih (T.erase e) (erase_ssubset he)
      (fun a h1 b h2 => (hb a h1).trans (ha b h2))
      (fun a h1 => skip a (mem_erase.mp h1).2)
    have ne := notMem_erase e T
    have goal : Ready W.value I.d2 I.d3 (Prefix W (insert e (T.erase e))) := by
      refine pr.step W.positive I.d3_pos I.d3_le_d2 (W.total tied) (W.event e)
        (by rw [W.event_sum]; exact skip e he) ?_
      rintro i j k i' j' k' ⟨p,q,r,hp,hq,hr',hd⟩ hf hl hm hn
      obtain ⟨p',hp',he₁⟩ := next_path hr hb ha ne hl hp
      obtain ⟨q',hq',he₂⟩ := next_path hr hb ha ne hm hq
      obtain ⟨r',hr'',he₃⟩ := next_path hr hb ha ne hn hr'
      refine ⟨p',q',r',hp',hq',hr'',fun a hmem => ?_⟩
      rw [he₁ _ hmem,he₂ _ hmem,he₃ _ hmem]
      rcases mem_insert.mp hmem with rfl|hm'
      · rw [hp.2 _ ne,hq.2 _ ne,hr'.2 _ ne]
        have ind (i : Ω) (d : ℝ) :
            (if i ∈ W.event a then d else 0) = d * ((W.path i).flow a : ℝ) := by
          rcases (W.path i).flow_eq_zero_or_one a with hh|hh <;> simp [Data.event,hh]
        rw [load,ind,ind,ind,Data.event_sum] at hf
        exact hf
      exact hd a hm'
    rwa [insert_erase he] at goal


private theorem selected (W : Data X Ω) {G : Ω → Ω → Ω → Prop}
    (h : Ready W.value I.d2 I.d3 G)
    (hh : I.d2 + I.d3 < X.aggregate H) (hg : 0 < X.aggregate g) :
    ∃ i ∈ W.event H, ∃ j ∈ W.event H, ∃ k ∈ W.event g, G i j k := by
  have nonempty {a : A} (h : 0 < X.aggregate a) : (W.event a).Nonempty := by
    by_contra hem
    rw [← W.event_sum,not_nonempty_iff_eq_empty.mp hem,sum_empty] at h
    exact h.false
  rw [← W.event_sum H] at hh
  have bigger : I.d2+I.d3 < ∑ i ∈ W.event H ∪ W.event g, W.value i :=
    hh.trans_le (sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun i _ _ => (W.positive i).le))
  have pos : 0 < X.aggregate H := by rw [← W.event_sum]; linarith [I.d2_pos,I.d3_pos]
  apply h.choose _ _ _ (nonempty pos) (nonempty pos) (nonempty hg)
  · rw [union_idempotent]
    linarith [I.d3_pos]
  · exact (lt_add_of_pos_left _ I.d2_pos).trans bigger
  · exact (lt_add_of_pos_left _ I.d2_pos).trans bigger
  rwa [union_idempotent]

omit [DecidableEq Ω] [Fintype Ω] in
private theorem restrict {t : V} (h : Split X C H)
    (ht : t ∉ C) (ha : e ∈ outCut tail head C) (p : DirectedPath tail head I.source t)
    (hs : Supported X.aggregate p) (he : p.flow e = 1) :
    ∃ q : DirectedPath tail head I.source (head e),
      Supported (early tail C X.aggregate) q ∧ ∀ a, q.flow a = early tail C p.flow a := by
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head (h.ne ha)
    I.dag (early tail C p.flow) (fun a => by unfold early; split; exact p.flow_nonneg a; exact le_rfl)
    (early_path h.init h.src ht p ha he)
  refine ⟨q,fun a h1 => ?_,fun a => (hq a).symm⟩
  rw [← hq] at h1
  unfold early at h1 ⊢
  split at h1
  · rw [if_pos ‹tail a ∈ C›]
    exact hs a h1
  contradiction

omit [DecidableEq Ω] [Fintype Ω] [Fintype V] in
private theorem exit_value (h : Split X C H) {t : V}
    (p : DirectedPath tail head I.source t) (ht : t ∉ C)
    (ha : e ∈ outCut tail head C) (he : p.flow e = 1)
    {a : A} (hm : a ∈ outCut tail head C) :
    p.flow a = if a = e then 1 else 0 := by
  split
  · subst a
    exact he
  rename_i hne
  have hle := sum_le_sum_of_subset_of_nonneg (f := p.flow)
    (show ({a,e} : Finset A) ⊆ outCut tail head C from
      insert_subset hm (singleton_subset_iff.mpr ha)) (fun a _ _ => p.flow_nonneg a)
  rw [sum_pair hne,he,path_sum h.init h.src ht p] at hle
  exact le_antisymm (by omega) (p.flow_nonneg a)

/-- Forward selection supplies a blue prefix whenever the internal events
avoid the open middle interval. The selected crossings are fixed individually. -/
theorem blue (h : Split X C H) (hg : g ∈ outCut tail head C) (pos : 0 < X.aggregate g)
    (ne : g ≠ H)
    (skip : ∀ a, head a ∈ C → X.aggregate a ≤ I.d2 ∨ I.d2+I.d3 ≤ X.aggregate a) :
    Blue tail head I.source (head H) (head g) (early tail C X.aggregate) I.d2 I.d3 := by
  classical
  obtain ⟨w,⟨W⟩⟩ := Packets.data X
  obtain ⟨ρ,hr,order,_⟩ := ranked I.dag h.init I.source
  let T := univ.filter (fun a => head a ∈ C)
  have tst (a : A) : a ∈ T ↔ head a ∈ C := by simp [T]
  have ready' := ready W h.tied hr T
    (fun a ha e he => (order _ ((tst a).mp ha) _ (fun hh => he ((tst e).mpr hh))).le)
    (fun a ha => skip a ((tst a).mp ha))
  obtain ⟨i,hi,j,hj,k,hk,p,q,r,hp,hq,hr',hf⟩ := selected W ready' h.high pos
  have hh : H ∈ outCut tail head C := mem_filter.mpr ⟨mem_univ _,h.left,h.right⟩
  have hex {l} {P : Route W l} (hP : Active W T P) {a}
      (ha : a ∈ outCut tail head C) (hl : l ∈ W.event a) : P.flow a = 1 :=
    (hP.2 a (fun he => (mem_filter.mp ha).2.2 ((tst _).mp he))).trans (mem_filter.mp hl).2
  have ph := hex hp hh hi
  have qh := hex hq hh hj
  have rg := hex hr' hg hk
  obtain ⟨P,hP,p'⟩ := restrict h (h.dest _) hh p hp.1 ph
  obtain ⟨Q,hQ,q'⟩ := restrict h (h.dest _) hh q hq.1 qh
  obtain ⟨R,hR,r'⟩ := restrict h (h.dest _) hg r hr'.1 rg
  refine ⟨P,Q,R,hP,hQ,hR,fun a => ?_⟩
  rw [p',q',r']
  by_cases ht : tail a ∈ C
  case neg => simp [early,ht,I.d2_pos.le]
  simp only [early,if_pos ht]
  by_cases ha : head a ∈ C
  · exact hf _ ((tst a).mpr ha)
  have hm : a ∈ outCut tail head C := mem_filter.mpr ⟨mem_univ _,ht,ha⟩
  rw [exit_value h p (h.dest _) hh ph hm,exit_value h q (h.dest _) hh qh hm,
      exit_value h r (h.dest _) hg rg hm]
  by_cases he : a = H
  · subst a
    rw [if_pos (show H=H from rfl)]
    simp only [if_neg (Ne.symm ne), Int.cast_one,Int.cast_zero,mul_one,mul_zero,
      add_zero,abs_le]
    constructor <;> linarith [h.high,h.tied,Direct.total_bound X H,I.d3_pos,I.d3_le_d2]
  have sm := h.small_cross hm he
  have nn := (X.isFractional tail head).1 a
  rw [if_neg he]
  split_ifs <;> simp only [Int.cast_one,Int.cast_zero,mul_one,mul_zero,zero_add,abs_le] <;>
    constructor <;> linarith [I.d3_pos,I.d3_le_d2]

/-- This conclusion concerns every frontier obstruction, irrespective
of how the crossing was selected. -/
theorem middle (h : Obstruction X C H g) :
    ∃ M, head M ∈ C ∧ I.d2 < X.aggregate M ∧ X.aggregate M < I.d2+I.d3 := by
  by_contra! hn
  apply h.noBlue
  refine blue h.toSplit h.crossing h.positive (fun he => h.distinct (congrArg head he)) ?_
  exact fun a ha => or_iff_not_imp_left.mpr (fun hx => hn a ha (not_le.mp hx))


/-- Extend the cut argument of Detour.major to one specified arc M above D.
Only that arc needs a charge, strictly below b. -/
theorem major_one {s u f : V} {x : A → ℝ} {D b a : ℝ}
    (h : BluePrefix.Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s)
    (hm : D < x M) (ht : x M < D+b) :
    ∃ q : DirectedPath tail head s u,
      Supported x q ∧ q.flow M = 1 ∧ ∀ e, D+b ≤ x e → q.flow e = 1 := by
  let L (e : A) : ℤ := if D+b ≤ x e ∨ e = M then 1 else 0
  let U (e : A) : ExtendedUpper := if 0 < x e then none else some 0
  have hp := add_pos h.pos h.bp
  have vl : ExtendedBoundsValid L U := by
    intro e
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn
    by_cases he : 0 < x e
    · simp [U,he] at hn
    simp [U,he] at hn
    have hne : e ≠ M := fun eq => he (eq.symm ▸ h.pos.trans hm)
    simp [L,show ¬D+b ≤ x e from fun hh => he (hp.trans_le hh),hne,← hn]
  have cut : ExtendedHoffmanCutCondition tail head L U (endpointBalance s u 1) := by
    intro S
    by_cases hex : ∃ e ∈ outCut tail head S, 0 < x e
    · obtain ⟨e,he,hx'⟩ := hex
      exact Or.inl ⟨e,he,if_pos hx'⟩
    right
    have ho (e) (he : e ∈ outCut tail head S) : ¬0 < x e := fun hn => hex ⟨e,he,hn⟩
    have zero : ∑ e ∈ outCut tail head S, (U e).getD 0 = 0 :=
      sum_eq_zero fun e he => by simp [U,ho e he]
    rw [zero,sum_endpointBalance]
    obtain ⟨m,hm',hmD,_,_,eq⟩ := h.cut S
    have hz := sum_eq_zero (s := outCut tail head S) fun e he =>
      (not_lt.mp (ho e he)).antisymm (h.nn e)
    rw [crossing_identity,hz] at eq
    have hi := sum_nonneg (s := inCut tail head S) (fun e _ => h.nn e)
    have hl : (∑ e ∈ inCut tail head S, (L e : ℝ)) * (D+b) <
        (∑ e ∈ inCut tail head S, x e) + b := by
      rw [sum_mul]
      calc
        _ ≤ ∑ e ∈ inCut tail head S, (x e + if e = M then D+b-x M else 0) := by
          refine sum_le_sum (fun e _ => ?_)
          by_cases he : e = M
          · subst e
            simp [L]
          simp only [L,he,or_false,if_false,add_zero]
          split <;> push_cast <;> linarith [h.nn e]
        _ < _ := by
          rw [sum_add_distrib,sum_ite_eq']
          split <;> linarith [h.bp]
    have hbound : (∑ e ∈ inCut tail head S, (L e : ℝ)) <
        (if u ∈ S then (1:ℝ) else 0) - (if s ∈ S then 1 else 0) + 1 := by
      rw [← mul_lt_mul_iff_left₀ hp]
      split_ifs at * <;> linarith [h.bp,h.pos]
    have hl' : (∑ e ∈ inCut tail head S, L e) <
        (if u ∈ S then (1:ℤ) else 0) - (if s ∈ S then 1 else 0) + 1 := by
      exact_mod_cast hbound
    omega
  obtain ⟨y,hy,hb⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head hu hg y
    (fun e => (vl e).1.trans (hy e).1) hb
  refine ⟨q,fun e he => ?_,?_,fun e ha => ?_⟩
  · by_contra hn
    have hh := (hy e).2 0 (if_neg hn)
    rw [hq,he] at hh
    omega
  · exact (q.flow_le_one M).antisymm (by simpa [L,hq] using (hy M).1)
  exact (q.flow_le_one e).antisymm (by simpa [L,ha,hq] using (hy e).1)


variable {P : DirectedPath tail head I.source (I.terminal 2)}

/-- Force any one internal middle arc into a covering guide through H.
The order is intrinsic to the path and holds for every increasing rank. -/
theorem guide (h : Obstruction X C H g)
    (hp : Covers X.aggregate (I.d2+I.d3) P) (hh : P.flow H = 1)
    (mc : head M ∈ C) (lo : I.d2 < X.aggregate M) (up : X.aggregate M < I.d2+I.d3) :
    ∃ q : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) q ∧ q.flow M = 1 ∧ q.flow H = 1 ∧
      Q2.Endpoint.Before tail head q.flow M H := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have mm : trim X C H g M = X.aggregate M := by simp [trim,mc,h.init M mc]
  obtain ⟨q,hq,hqM,hlarge⟩ := major_one (h.trim_input h.crossing h.positive)
    I.dag (h.ne hH) (mm.symm ▸ lo) (mm.symm ▸ up)
  have hqH : q.flow H = 1 := hlarge H (by simpa [trim,h.left] using h.high.le)
  obtain ⟨ρ,hr,ho,_⟩ := ranked I.dag h.init I.source
  obtain ⟨r,hr'⟩ := change hr P q hh hqH (I.terminal_ne_source 2)
  have hm : r.flow M = 1 := by rw [hr',if_pos (ho _ (h.init M mc) _ h.right),hqM]
  have hk : r.flow H = 1 := by rw [hr',if_pos (hr H),hqH]
  have hs : Supported X.aggregate r := by
    intro e he
    rw [hr'] at he
    split at he
    · exact (hq e he).trans_le ((trim_le X C H g e).2.1.trans (trim_le X C H g e).2.2)
    exact hp.1 e he
  have ne : M ≠ H := fun eq => h.right (eq ▸ mc)
  have order := Q2.Endpoint.comparable_of_supported_path (N := r.flow) I.dag r
    (fun i hi => by rw [(r.flow_eq_one_iff_mem i).mpr hi]; decide)
    ((r.flow_eq_one_iff_mem _).mp hm) ((r.flow_eq_one_iff_mem _).mp hk) ne
  refine ⟨r,⟨hs,?_⟩,hm,hk,order.resolve_right (fun hn => ?_)⟩
  · intro z hz e he hx
    have hpe := hp.2 z hz e he hx
    by_cases heq : e = H
    · rwa [heq]
    rw [hr']
    split
    · rename_i lt
      have before := (arranged hr P hpe hh heq).resolve_right lt.not_ge
      have hc : head e ∈ C := Classical.byContradiction fun hn => before.not_gt (ho _ h.left _ hn)
      exact hlarge e (by simpa [trim,h.init e hc,hc] using hx)
    exact hpe
  exact (ho _ (h.init M mc) _ h.right).not_ge (Q2.Endpoint.rank_mono ρ hr hn)


open Q2.JointFractional Direct Depth

/- The boundary 2D is allowed here, so that the selected large arc
can be required to have mass strictly below 2D. -/
private theorem two_or_more (ht : I.d1 = I.d2) (p : Routing tail head I.source I.terminal)
    (hw : ⌊z X e⌋ ≤ pathLoad p e) (large : 2*I.d2 ≤ X.aggregate e) :
    |routingLoad tail head I.demand p e - X.aggregate e| ≤ I.d1 := by
  have two : 2 ≤ pathLoad p e := by
    refine le_trans (Int.le_floor.mpr ?_) hw
    rw [z,ForcedFull.mass,ht,sub_self,zero_mul,sub_zero,le_div_iff₀ I.d2_pos]
    simpa using large
  have lim := Direct.total_bound X e
  have bp := I.d3_pos
  have le := I.d3_le_d2
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1 * ((p 0).flow e : ℝ) + I.d2 * ((p 1).flow e : ℝ) +
    I.d3 * ((p 2).flow e : ℝ) - X.aggregate e| ≤ I.d1
  unfold pathLoad at two
  rcases (p 0).flow_eq_zero_or_one e with h0|h0 <;>
    rcases (p 1).flow_eq_zero_or_one e with h1|h1 <;>
    rcases (p 2).flow_eq_zero_or_one e with h2|h2 <;>
    simp only [h0,h1,h2,Int.cast_one,Int.cast_zero,mul_zero,mul_one,abs_le] at two ⊢
  all_goals grind

/-- The eligible frontier argument with only the open upper band as candidates. -/
private theorem band_split (ht : I.d1 = I.d2) (bad : Fails X)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    ∃ C H, Split X C H ∧ P.flow H = 1 ∧ X.aggregate H < 2*I.d2 ∧
      ∀ p : Routing tail head I.source I.terminal,
        (∀ a, head a ∉ C → ⌊z X a⌋ ≤ pathLoad p a ∧ pathLoad p a ≤ ⌈z X a⌉) → Late X C p := by
  obtain ⟨ρ,hr⟩ := I.dag
  let E := univ.filter fun a =>
    I.d2 + I.d3 < X.aggregate a ∧ X.aggregate a < 2*I.d2 ∧ P.flow a = 1
  have mem (a : A) : a ∈ E ↔ I.d2 + I.d3 < X.aggregate a ∧
      X.aggregate a < 2*I.d2 ∧ P.flow a = 1 := by simp [E]
  obtain ⟨e,he,hx,hu⟩ := bad.high ht hp
  obtain ⟨H,hH,hmax⟩ := exists_max_image E (fun a => ρ (head a))
    ⟨e,(mem e).mpr ⟨hx,hu,he⟩⟩
  obtain ⟨hh,hl,hpH⟩ := (mem H).mp hH
  have h2 := head_le hr P hpH
  let C := univ.filter fun v => ρ v < ρ (head H)
  have left : tail H ∈ C := by simp [C,hr H]
  have right : head H ∉ C := by simp [C]
  have init (a) (ha : head a ∈ C) : tail a ∈ C := by
    simp only [C,mem_filter,mem_univ,true_and] at ha ⊢
    exact (hr a).trans ha
  have hi : inCut tail head C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,hne,hm⟩ := mem_filter.mp he
    exact hne (init e hm)
  have hd : I.terminal 2 ∉ C := by simp [C,not_lt,h2]
  have hc := X.aggregate_cut_identity C
  have he := single_le_sum (f := X.aggregate)
    (fun e _ => (X.isFractional tail head).1 e)
    (show H ∈ outCut tail head C by simp [outCut,left,right])
  rw [hi,sum_empty,ht,if_neg hd] at hc
  have hs : I.source ∈ C ∧ I.terminal 0 ∉ C ∧ I.terminal 1 ∉ C := by
    split_ifs at hc <;> first | linarith [I.d2_pos,I.d3_pos] | tauto
  have h : Split X C H := by
    refine ⟨ht,init,hs.1,?_,left,right,hh⟩
    intro i
    fin_cases i
    · exact hs.2.1
    · exact hs.2.2
    exact hd
  refine ⟨C,H,h,hpH,hl,fun p hwin a ha => ?_⟩
  have win := hwin a fun hx => ha (init a hx)
  rcases lt_or_ge (X.aggregate a) (2*I.d2) with low|high
  · apply local_bound ht p win
    intro h1
    by_contra! hhigh
    obtain ⟨q,hq,heq⟩ := h.repair p hwin
    have hm := hmax a ((mem a).mpr ⟨hhigh,low,hp.2 q hq a ((heq a ha).trans h1) hhigh.le⟩)
    exact ha (mem_filter.mpr ⟨mem_univ _,(hr a).trans_le hm⟩)
  exact two_or_more ht p win.1 high

theorem band_obstruction (ht : I.d1 = I.d2) (bad : Fails X)
    (hp : Covers X.aggregate (I.d2+I.d3) P) :
    ∃ C H g, Obstruction X C H g ∧ P.flow H = 1 ∧ X.aggregate H < 2*I.d2 := by
  obtain ⟨C,H,h,hpH,hup,hL⟩ := band_split ht bad hp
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
  refine ⟨C,H,a,⟨h,ha,pos,?_,noBlue,⟨p,hl,hp,hh.1,hh.2,he⟩,hn⟩,hpH,hup⟩
  intro heq
  apply noBlue
  rw [heq]
  exact same_exit (h.input hH (by linarith [h.high,I.d2_pos,I.d3_pos])) I.dag (h.ne hH)

def Ordered (X : K3FractionalFlow tail head I) : Prop :=
  ∃ (P : DirectedPath tail head I.source (I.terminal 2)) (M H : A),
    Covers X.aggregate (I.d2+I.d3) P ∧
    I.d2 < X.aggregate M ∧ X.aggregate M < I.d2+I.d3 ∧
    I.d2+I.d3 < X.aggregate H ∧ X.aggregate H < 2*I.d2 ∧
    P.flow M = 1 ∧ P.flow H = 1 ∧ Q2.Endpoint.Before tail head P.flow M H

theorem necessary (ht : I.d1 = I.d2) (bad : Fails X) : Ordered X := by
  obtain ⟨P,hp⟩ := thread X ht
  obtain ⟨C,H,g,h,ph,hu⟩ := band_obstruction ht bad hp
  obtain ⟨M,mc,ml,mh⟩ := middle h
  obtain ⟨q,hq,qm,qh,hb⟩ := guide h hp ph mc ml mh
  exact ⟨q,M,H,hq,ml,mh,h.high,hu,qm,qh,hb⟩

def Target : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    Ordered Y → ∃ r : Routing u v K.source K.terminal, FinalGood u v Y r

theorem exact_target : C1.ThreeDemands ↔ Target := by
  rw [EqualTop.iff_band]
  constructor
  · rintro h V A _ _ _ _ u v K Y ht ho he ⟨_,_,H,_,_,_,hh,hu,_⟩
    exact h V A u v K Y ht ho he ⟨H,hh,hu⟩
  intro h V A _ _ _ _ u v K Y ht ho he _
  by_contra bad
  exact bad (h V A u v K Y ht ho he (necessary he bad))

end Msverify.K3.ForwardOrder
