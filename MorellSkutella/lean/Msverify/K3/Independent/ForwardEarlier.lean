import Msverify.K3.Independent.ForwardFree
import Msverify.K3.Independent.ForwardOrder

/-! A positive support predecessor of an internal middle arc. -/

namespace Msverify.K3.ForwardEarlier

open Finset Forward Packets Omit Detour Frontier Q2.Endpoint

variable {V A Ω : Type*} [Fintype V] [Fintype A] [Fintype Ω] [DecidableEq V] [DecidableEq A]
  [DecidableEq Ω] {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {W : Data X Ω}
  {C : Finset V} {T : Finset A} {a H g e M : A} {ρ : V → ℕ} {i j k i' : Ω}

def Middle (X : K3FractionalFlow tail head I) (e : A) : Prop :=
  I.d2 < X.aggregate e ∧ X.aggregate e < I.d2+I.d3

def Sensitive (X : K3FractionalFlow tail head I) (e : A) : Prop :=
  Middle X e ∨ X.aggregate e < I.d3 ∨ 2*I.d2 < X.aggregate e

def Earlier (X : K3FractionalFlow tail head I) (a e : A) : Prop :=
  0 < X.aggregate a ∧ 0 < X.aggregate e ∧ Before tail head (aggregateSupport X) a e

omit [Fintype V] [DecidableEq A] in
private theorem Earlier.chain {z : A} (h : Earlier X a e) (h' : Earlier X e z) :
    Earlier X a z :=
  ⟨h.1,h'.2.1,h.2.2.trans h'.2.2 ((aggregateSupport_pos X e).mpr h.2.1)⟩

omit [Fintype V] [DecidableEq A] in
private theorem Earlier.ordered (h : Earlier X a e)
    (hr : ∀ i, ρ (tail i) < ρ (head i)) : ρ (head a) < ρ (head e) :=
  (rank_mono ρ hr h.2.2).trans_lt (hr e)

omit [Fintype V] [DecidableEq A] in
private theorem Earlier.ne (h : Earlier X a e) : a ≠ e := by
  rintro rfl
  exact before_irrefl I.dag _ _ h.2.2

private theorem compare {t} (q : DirectedPath tail head I.source t)
    (hs : Supported X.aggregate q) (ha : q.flow a = 1) (he : q.flow e = 1) (ne : a ≠ e) :
    Earlier X a e ∨ Earlier X e a := by
  have hh := comparable_of_supported_path (N := aggregateSupport X) I.dag q
    (fun z hz => (aggregateSupport_pos X z).mpr (hs z ((q.flow_eq_one_iff_mem _).mpr hz)))
    ((q.flow_eq_one_iff_mem _).mp ha) ((q.flow_eq_one_iff_mem _).mp he) ne
  exact hh.imp (fun h => ⟨hs _ ha,hs _ he,h⟩) (fun h => ⟨hs _ he,hs _ ha,h⟩)

private def Initial (X : K3FractionalFlow tail head I) (T : Finset A) : Prop :=
  ∀ a e, Earlier X a e → e ∈ T → a ∈ T

private def LastArc (X : K3FractionalFlow tail head I) (T : Finset A) (e : A) : Prop :=
  ∀ a ∈ T, ¬ Earlier X e a

omit [Fintype V] in
private theorem Initial.pop (init : Initial X T) (last : LastArc X T e) :
    Initial X (T.erase e) := by
  intro a z h hz
  have h' := (mem_erase.mp hz).2
  exact mem_erase.mpr ⟨fun he => last z h' (he ▸ h),init a z h h'⟩

/- Agreement on unprocessed events, as in ForwardOrder. The ordering
here is by positive support only, so at a switch we use comparability
on both paths to preserve arcs which are unrelated in the rank order. -/
private def Active (W : Data X Ω) (T : Finset A) {i : Ω} (p : Route W i) : Prop :=
  Supported X.aggregate p ∧ Matches W T p

private def Prefix (W : Data X Ω) (T : Finset A) (i j k : Ω) : Prop :=
  ∃ (l : Route W i) (r : Route W j) (z : Route W k),
    Active W T l ∧ Active W T r ∧ Active W T z ∧
    ∀ a ∈ T, |I.d2 * (l.flow a : ℝ) + I.d2 * (r.flow a : ℝ) +
      I.d3 * (z.flow a : ℝ) - X.aggregate a| ≤ I.d2

omit [DecidableEq Ω] [Fintype V] in
private theorem ref_supported (W : Data X Ω) (i : Ω) : Supported X.aggregate (W.path i) := by
  intro a ha
  rw [← W.event_sum a]
  exact (W.positive i).trans_le (single_le_sum (f := W.value)
    (fun i _ => (W.positive i).le) (mem_filter.mpr ⟨mem_univ _,ha⟩))

omit [DecidableEq Ω] in
private theorem next_path (init : Initial X T) (last : LastArc X T e) (he : e ∈ T)
    (hx : Exchange (W.event e) i i') {q : Route W i} (h : Active W (T.erase e) q) :
    ∃ r : Route W i', Active W T r ∧ ∀ a ∈ T, r.flow a = q.flow a := by
  rcases hx with rfl|⟨hi,hi'⟩
  · exact ⟨q,⟨h.1,fun a ha => h.2 a (fun hm => ha (mem_erase.mp hm).2)⟩,fun _ _ => rfl⟩
  have hq : q.flow e = 1 := (h.2 e (notMem_erase _ _)).trans (mem_filter.mp hi).2
  have hw : (W.path i').flow e = 1 := (mem_filter.mp hi').2
  have hs := ref_supported W i'
  obtain ⟨ρ,hr⟩ := I.dag
  obtain ⟨r,eq⟩ := change hr (W.path i') q hw hq (I.terminal_ne_source _)
  refine ⟨r,⟨fun a ha => ?_,fun a ha => ?_⟩,fun a ha => ?_⟩
  · rw [eq] at ha
    split at ha
    · exact h.1 a ha
    exact hs a ha
  · rw [eq]
    split
    · rename_i hl
      have zero {t} (p : DirectedPath tail head I.source t) (hs' : Supported X.aggregate p)
          (hp : p.flow e = 1) : p.flow a = 0 := by
        refine (p.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
        rcases compare p hs' h1 hp (fun eq => ha (eq.symm ▸ he)) with h'|h'
        · exact ha (init a e h' he)
        exact hl.not_ge (rank_mono ρ hr h'.2.2)
      rw [zero q h.1 hq,zero (W.path i') hs hw]
    rfl
  rw [eq]
  split
  · rfl
  rename_i hn
  have zero {t} (p : DirectedPath tail head I.source t) (hs' : Supported X.aggregate p)
      (hp : p.flow e = 1) : p.flow a = 0 := by
    refine (p.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
    have ne : a ≠ e := by rintro rfl; exact hn (hr _)
    rcases compare p hs' h1 hp ne with h'|h'
    · exact hn ((hr _).trans (h'.ordered hr))
    exact last a ha h'
  rw [zero q h.1 hq,zero (W.path i') hs hw]

private theorem extend_event (W : Data X Ω) (init : Initial X T)
    (last : LastArc X T e) (he : e ∈ T) :
    Move W.value I.d2 I.d3 (W.event e) (Prefix W (T.erase e)) (Prefix W T) := by
  rintro i j k i' j' k' ⟨p,q,r,hp,hq,hr,hd⟩ hf hl hm hn
  obtain ⟨p',hp',he₁⟩ := next_path init last he hl hp
  obtain ⟨q',hq',he₂⟩ := next_path init last he hm hq
  obtain ⟨r',hr',he₃⟩ := next_path init last he hn hr
  refine ⟨p',q',r',hp',hq',hr',fun a ha => ?_⟩
  rw [he₁ _ ha,he₂ _ ha,he₃ _ ha]
  by_cases eq : a = e
  · subst a
    have ne := notMem_erase e T
    rw [hp.2 _ ne,hq.2 _ ne,hr.2 _ ne]
    have ind (i : Ω) (d : ℝ) :
        (if i ∈ W.event e then d else 0) = d * ((W.path i).flow e : ℝ) := by
      rcases (W.path i).flow_eq_zero_or_one e with hh|hh <;> simp [Data.event,hh]
    rw [load,ind,ind,ind,Data.event_sum] at hf
    exact hf
  exact hd a (mem_erase.mpr ⟨eq,ha⟩)


omit [Fintype V] [DecidableEq Ω] in
private theorem prefix_empty (W : Data X Ω) (i j k : Ω) : Prefix W ∅ i j k :=
  ⟨W.path i,W.path j,W.path k,⟨ref_supported W i,fun _ _ => rfl⟩,
    ⟨ref_supported W j,fun _ _ => rfl⟩,⟨ref_supported W k,fun _ _ => rfl⟩,by simp⟩

private theorem free_prefix (W : Data X Ω) (tied : I.d1 = I.d2)
    (init : Initial X T) (ok : ∀ a ∈ T, 0 < X.aggregate a → ¬Sensitive X a) :
    Free W.value I.d2 (Prefix W T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact free_initial _ _ (prefix_empty W)
    obtain ⟨ρ,hr⟩ := I.dag
    obtain ⟨e,he,hm⟩ := exists_max_image T (fun a => ρ (head a)) h
    have last : LastArc X T e := fun a ha hh => (hh.ordered hr).not_ge (hm a ha)
    have pr := ih (T.erase e) (erase_ssubset he) (init.pop last)
      (fun a ha => ok a (mem_erase.mp ha).2)
    have low := (X.isFractional tail head).1 e
    have safe := ok e he
    unfold Sensitive Middle at safe
    have bp := I.d3_pos
    have dp := I.d2_pos
    refine pr.step W.positive bp I.d3_le_d2 (W.total tied) ?_ ?_ (extend_event W init last he)
    · rw [W.event_sum]
      grind
    rw [W.event_sum]
    grind

omit [DecidableEq Ω] in
private theorem apart (W : Data X Ω)
    (ha : ¬Earlier X a e) (he : ¬Earlier X e a) (ne : a ≠ e) :
    Disjoint (W.event a) (W.event e) := by
  refine disjoint_left.mpr (fun i hi hj => ?_)
  exact (compare _ (ref_supported W i) (mem_filter.mp hi).2 (mem_filter.mp hj).2 ne).elim ha he

private theorem no_three (W : Data X Ω) (tied : I.d1 = I.d2) {z : A}
    (ma : Middle X a) (me : Middle X e) (mz : Middle X z)
    (h₁ : Disjoint (W.event a) (W.event e)) (h₂ : Disjoint (W.event a) (W.event z))
    (h₃ : Disjoint (W.event e) (W.event z)) : False := by
  have ht := sum_le_univ_sum_of_nonneg (s := W.event a ∪ W.event e ∪ W.event z)
    (f := W.value) (fun i => (W.positive i).le)
  rw [sum_union (disjoint_union_left.mpr ⟨h₂,h₃⟩),sum_union h₁,W.event_sum,W.event_sum,
    W.event_sum,W.total tied] at ht
  linarith [I.d3_le_d2,ma.1,me.1,mz.1]

/-- Every strict support predecessor of a middle arc must be insensitive
to the light position for the free stage below. -/
private def Clean (X : K3FractionalFlow tail head I) (T : Finset A) : Prop :=
  ∀ a e, e ∈ T → Middle X e → Earlier X a e → ¬Sensitive X a

omit [Fintype V] in
private theorem Clean.restrict (h : Clean X T) (a : A) : Clean X (T.erase a) :=
  fun i j hj => h i j (mem_erase.mp hj).2

omit [DecidableEq Ω] in
private theorem Clean.disjoint (h : Clean X T) (W : Data X Ω)
    (ha : a ∈ T) (he : e ∈ T) (ma : Middle X a) (me : Middle X e) (ne : a ≠ e) :
    Disjoint (W.event a) (W.event e) :=
  apart W (fun hh => h a e he me hh (Or.inl ma))
    (fun hh => h e a ha ma hh (Or.inl me)) ne

/- Remaining set when all maximal events are middle events. -/
private def FinalLayer (X : K3FractionalFlow tail head I) (T : Finset A) : Prop :=
  ∀ a ∈ T, Middle X a ∨ ∃ e ∈ T, Middle X e ∧ Earlier X a e

omit [Fintype V] [DecidableEq A] in
private theorem FinalLayer.last (h : FinalLayer X T) (ok : Clean X T)
    (me : Middle X e) : LastArc X T e := by
  intro a ha he
  rcases h a ha with m|⟨z,hz,m,hz'⟩
  · exact ok e a ha m he (Or.inl me)
  exact ok e z hz m (he.chain hz') (Or.inl me)

omit [Fintype V] [DecidableEq A] in
private theorem FinalLayer.safe (h : FinalLayer X T) (ok : Clean X T)
    (ha : a ∈ T) (ma : ¬Middle X a) : ¬Sensitive X a := by
  obtain ⟨e,he,me,he'⟩ := (h a ha).resolve_left ma
  exact ok a e he me he'

private theorem finish_layer (W : Data X Ω) (tied : I.d1 = I.d2)
    (init : Initial X T) (ok : Clean X T) (h : FinalLayer X T)
    (he : e ∈ T) (me : Middle X e) : Ready W.value I.d2 I.d3 (Prefix W T) := by
  have last := h.last ok me
  have init' := init.pop last
  have mv := extend_event W init last he
  by_cases second : ∃ a ∈ T.erase e, Middle X a
  case neg =>
    have safe (a) (ha : a ∈ T.erase e) (_ : 0 < X.aggregate a) : ¬Sensitive X a :=
      h.safe ok (mem_erase.mp ha).2 (fun ma => second ⟨a,ha,ma⟩)
    exact (free_prefix W tied init' safe).middle W.positive I.d3_pos I.d3_le_d2 (W.total tied)
      (by rw [W.event_sum]; exact me.1) (by rw [W.event_sum]; exact me.2) mv
  obtain ⟨a,ha,ma⟩ := second
  obtain ⟨ne,ha'⟩ := mem_erase.mp ha
  have last' : LastArc X (T.erase e) a := fun z hz => h.last ok ma z (mem_erase.mp hz).2
  have dis := ok.disjoint W ha' he ma me ne
  have safe (z) (hz : z ∈ (T.erase e).erase a) (_ : 0 < X.aggregate z) : ¬Sensitive X z := by
    obtain ⟨nza,hz'⟩ := mem_erase.mp hz
    obtain ⟨nze,hz''⟩ := mem_erase.mp hz'
    apply h.safe ok hz''
    intro mz
    exact no_three W tied ma me mz dis (ok.disjoint W ha' hz'' ma mz nza.symm)
      (ok.disjoint W he hz'' me mz nze.symm)
  exact (free_prefix W tied (init'.pop last') safe).pair W.positive I.d3_pos I.d3_le_d2
    (W.total tied) (by rw [W.event_sum]; exact ma.1) (by rw [W.event_sum]; exact ma.2)
    (by rw [W.event_sum]; exact me.1) (by rw [W.event_sum]; exact me.2)
    dis (extend_event W init' last' ha) mv

private theorem ready (W : Data X Ω) (tied : I.d1 = I.d2)
    (init : Initial X T) (ok : Clean X T) : Ready W.value I.d2 I.d3 (Prefix W T) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact Forward.initial _ _ _ (prefix_empty W)
    by_cases layer : FinalLayer X T
    · obtain ⟨a,ha⟩ := h
      rcases layer a ha with ma|⟨e,he,me,_⟩
      · exact finish_layer W tied init ok layer ha ma
      exact finish_layer W tied init ok layer he me
    let U := T.filter (fun a => ¬Middle X a ∧ ∀ e ∈ T, Middle X e → ¬ Earlier X a e)
    have ne : U.Nonempty := by
      unfold FinalLayer at layer
      push Not at layer
      obtain ⟨a,ha,ma,hh⟩ := layer
      exact ⟨a,mem_filter.mpr ⟨ha,ma,hh⟩⟩
    obtain ⟨ρ,hr⟩ := I.dag
    obtain ⟨e,he,hm⟩ := exists_max_image U (fun a => ρ (head a)) ne
    obtain ⟨he',me,no⟩ := mem_filter.mp he
    have last : LastArc X T e := by
      intro a ha ord
      exact (ord.ordered hr).not_ge (hm a (mem_filter.mpr ⟨ha,fun ma => no a ha ma ord,
        fun z hz mz hz' => no z hz mz (ord.chain hz')⟩))
    have pr := ih (T.erase e) (erase_ssubset he') (init.pop last) (ok.restrict e)
    refine pr.step W.positive I.d3_pos I.d3_le_d2 (W.total tied) (W.event e) ?_
      (extend_event W init last he')
    rw [W.event_sum]
    unfold Middle at me
    exact or_iff_not_imp_left.mpr fun h => not_lt.mp (fun h' => me ⟨not_le.mp h,h'⟩)


/- Restrict three full paths to their initial parts, using the same
crossing and support calculation as ForwardOrder.blue. -/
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


def Pattern (X : K3FractionalFlow tail head I) (C : Finset V) : Prop :=
  ∃ a M, head a ∈ C ∧ head M ∈ C ∧ Sensitive X a ∧ Middle X M ∧ Earlier X a M

theorem blue (h : Split X C H) (hg : g ∈ outCut tail head C) (pos : 0 < X.aggregate g)
    (ne : g ≠ H) (skip : ¬Pattern X C) :
    Blue tail head I.source (head H) (head g) (early tail C X.aggregate) I.d2 I.d3 := by
  classical
  obtain ⟨w,⟨W⟩⟩ := Packets.data X
  obtain ⟨ρ,hr,order,_⟩ := ranked I.dag h.init I.source
  let T := univ.filter (fun a => head a ∈ C)
  have tst (a : A) : a ∈ T ↔ head a ∈ C := by simp [T]
  have init : Initial X T := by
    intro a e he he'
    apply (tst a).mpr
    by_contra hn
    exact (he.ordered hr).asymm (order _ ((tst _).mp he') _ hn)
  have ok : Clean X T := fun a e he m pr bad =>
    skip ⟨a,e,(tst _).mp (init a e pr he),(tst _).mp he,bad,m,pr⟩
  have pr := ready W h.tied init ok
  have nz {a : A} (h : 0 < X.aggregate a) : (W.event a).Nonempty := by
    by_contra hn
    rw [← W.event_sum,not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
    exact h.false
  have high := h.high
  have nh := nz (show 0 < X.aggregate H by linarith [I.d2_pos,I.d3_pos])
  rw [← W.event_sum H] at high
  have hu := high.trans_le (sum_le_sum_of_subset_of_nonneg
    (show W.event H ⊆ W.event H ∪ W.event g from subset_union_left)
    (fun i _ _ => (W.positive i).le))
  have hh' := (lt_add_of_pos_left _ I.d2_pos).trans hu
  obtain ⟨i,hi,j,hj,k,hk,p,q,r,hp,hq,hr',hf⟩ := pr.choose _ _ _ nh nh (nz pos)
    (by rw [union_idempotent]; linarith [I.d3_pos]) hh' hh' (by rwa [union_idempotent])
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

/-- This requirement concerns every frontier obstruction, with no guide assumption. -/
theorem obstruction (h : Obstruction X C H g) : Pattern X C := by
  by_contra hn
  exact h.noBlue (blue h.toSplit h.crossing h.positive
    (fun he => h.distinct (congrArg head he)) hn)

variable {P : DirectedPath tail head I.source (I.terminal 2)}

theorem guide (h : Obstruction X C H g)
    (hp : Covers X.aggregate (I.d2+I.d3) P) (hh : P.flow H = 1) :
    ∃ (a M : A) (q : DirectedPath tail head I.source (I.terminal 2)),
      head a ∈ C ∧ head M ∈ C ∧ Sensitive X a ∧ Middle X M ∧ Earlier X a M ∧
      Covers X.aggregate (I.d2+I.d3) q ∧ q.flow M = 1 ∧ q.flow H = 1 ∧
      Before tail head q.flow M H := by
  obtain ⟨a,M,ha,hm,sa,m,pr⟩ := obstruction h
  obtain ⟨q,hq,qm,qh,hb⟩ := ForwardOrder.guide h hp hh hm m.1 m.2
  exact ⟨a,M,q,ha,hm,sa,m,pr,hq,qm,qh,hb⟩

def Ordered (X : K3FractionalFlow tail head I) : Prop :=
  ∃ (a M H : A) (q : DirectedPath tail head I.source (I.terminal 2)),
    Sensitive X a ∧ Middle X M ∧ Earlier X a M ∧
    I.d2+I.d3 < X.aggregate H ∧ X.aggregate H < 2*I.d2 ∧
    Covers X.aggregate (I.d2+I.d3) q ∧ q.flow M = 1 ∧ q.flow H = 1 ∧
    Before tail head q.flow M H

open Direct Depth

theorem necessary (ht : I.d1 = I.d2) (bad : Fails X) : Ordered X := by
  obtain ⟨P,hp⟩ := thread X ht
  obtain ⟨C,H,g,h,ph,hu⟩ := ForwardOrder.band_obstruction ht bad hp
  obtain ⟨a,M,q,_,_,sa,m,pr,hq,qm,qh,hb⟩ := guide h hp ph
  exact ⟨a,M,H,q,sa,m,pr,h.high,hu,hq,qm,qh,hb⟩

def Target : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    Ordered Y → ∃ r : Routing u v K.source K.terminal, FinalGood u v Y r

theorem exact_target : C1.ThreeDemands ↔ Target := by
  rw [ForwardOrder.exact_target]
  constructor
  · rintro h V A _ _ _ _ u v K Y ht ho he ⟨_,M,H,q,_,m,_,hh,hu,hq,qm,qh,hb⟩
    exact h V A u v K Y ht ho he ⟨q,M,H,hq,m.1,m.2,hh,hu,qm,qh,hb⟩
  intro h V A _ _ _ _ u v K Y ht ho he _
  by_contra bad
  exact bad (h V A u v K Y ht ho he (necessary he bad))

end Msverify.K3.ForwardEarlier
