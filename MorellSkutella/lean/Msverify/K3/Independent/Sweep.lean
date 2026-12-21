/- Reverse arc sweeps with one additional occupied vertex on a merge. -/
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify.K3.Independent

open Finset

variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
  [DecidableEq V] [DecidableEq A] [DecidableEq I]

section Local

variable {D : ℝ} {d : I → ℝ}

/- A subset whose weight is near a prescribed lower bound. -/
omit [Fintype I] in
theorem subset_mass (hd : ∀ i, d i ≤ D) (S : Finset I) {L : ℝ}
    (hl : L ≤ ∑ i ∈ S, d i) :
    ∃ T ⊆ S, L ≤ ∑ i ∈ T, d i ∧ ∑ i ∈ T, d i ≤ max 0 (L+D) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,Subset.rfl,hl,?_⟩
    rw [sum_empty]
    exact le_max_left _ _
  | @insert i S hi ih =>
    by_cases h : L ≤ ∑ j ∈ S, d j
    · obtain ⟨T,hT,h₁,h₂⟩ := ih h
      exact ⟨T,hT.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert i S,Subset.rfl,hl,le_trans ?_ (le_max_right _ _)⟩
      rw [sum_insert hi]
      linarith [hd i]

/- Moving a subset from an origin of mass x to a receiver.  The two
old errors are a and b.  An exact drain must move every token. -/
omit [Fintype I] in
theorem transfer (hd : ∀ i, d i ≤ D) (S : Finset I) {x q a b : ℝ}
    (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |a+b| ≤ D)
    (ht : (∑ i ∈ S, d i) = x+a) (hq : 0 < q) (hx : q ≤ x) :
    ∃ T ⊆ S, (q = x → T = S) ∧
      |(∑ i ∈ T, d i) - q| ≤ D ∧
      |a - ((∑ i ∈ T, d i) - q)| ≤ D ∧
      |b + ((∑ i ∈ T, d i) - q)| ≤ D := by
  by_cases heq : q = x
  · subst q
    refine ⟨S,Subset.rfl,fun _ => rfl,?_⟩
    rw [ht,add_sub_cancel_left,sub_self,abs_zero,add_comm b a]
    exact ⟨ha,(abs_nonneg a).trans ha,hc⟩
  have hD := (abs_nonneg a).trans ha
  rw [abs_le] at ha hb hc
  let L := max (q-D) (max (q+a-D) (q-b-D))
  let U := min (q+D) (min (q+a+D) (q-b+D))
  have hL : L ≤ ∑ i ∈ S, d i := by
    rw [ht]
    simp only [L,max_le_iff]
    constructor
    · linarith
    constructor <;> linarith
  have hU : max 0 (L+D) ≤ U := by
    simp only [U,L,max_le_iff,le_min_iff,← max_add_add_right]
    all_goals (repeat' constructor) <;> linarith
  obtain ⟨T,hT,h₁,h₂⟩ := subset_mass hd S hL
  have h₃ := h₂.trans hU
  simp only [L,U,max_le_iff,le_min_iff] at h₁ h₃
  refine ⟨T,hT,fun h => (heq h).elim,?_⟩
  simp only [abs_le]
  (repeat' constructor) <;> linarith
end Local

/-- The input mass moved backwards on an arc from t to h. -/
noncomputable def move (μ : V → ℝ) (h t : V) (q : ℝ) (v : V) : ℝ :=
  μ v + ((if t = v then q else 0) - if h = v then q else 0)

/-- Sufficient input-only check at a transfer. -/
def Safe (μ : V → ℝ) (C : Finset V) (h t : V) : Prop :=
  h ∉ C ∨ t ∉ C ∨ μ t = 0 ∨ ∃ z, ∀ v ∈ C, v ≠ h → v ≠ t → v ≠ z → μ v = 0

noncomputable def mass (d : I → ℝ) (p : I → V) (v : V) : ℝ :=
  ∑ i, if p i = v then d i else 0

/-- The location of every label after moving the labels in T. -/
def relocate (p : I → V) (T : Finset I) (t : V) (i : I) : V :=
  if i ∈ T then t else p i

omit [Fintype V] in
theorem mass_move (d : I → ℝ) (p : I → V) (T : Finset I) (h t : V)
    (hT : T ⊆ univ.filter (fun i => p i = h)) :
    mass d (relocate p T t) = move (mass d p) h t (∑ i ∈ T, d i) := by
  funext v
  have ht : (∑ i ∈ T, d i) = ∑ i, if i ∈ T then d i else 0 := by
    rw [←sum_filter]
    simp
  rw [move,ht,mass,mass,ite_sum_zero,ite_sum_zero,
    ←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · have hp := (mem_filter.mp (hT hi)).2
    simp [relocate,hi,hp]
  · simp [relocate,hi]

structure State (D : ℝ) (d : I → ℝ) (μ : V → ℝ) (p : I → V) (C : Finset V) : Prop where
  fresh : ∀ v, v ∉ C → mass d p v = μ v
  nonneg : ∀ v, 0 ≤ μ v
  vacant : ∀ v, μ v = 0 → ∀ i, p i ≠ v
  error : ∀ v, |mass d p v - μ v| ≤ D
  zero : ∑ v, (mass d p v - μ v) = 0

variable {D : ℝ} {d : I → ℝ} {μ : V → ℝ} {p : I → V}
  {h t : V} {q : ℝ} {C : Finset V}

omit [Fintype V] [DecidableEq I] in
theorem mass_zero (d : I → ℝ) (v : V) (hp : ∀ i, p i ≠ v) :
    mass d p v = 0 := by
  simp [mass,hp]

omit [DecidableEq I] in
theorem State.pair (st : State D d μ p C) (ht : h ≠ t) (safe : Safe μ C h t) :
    |(mass d p h - μ h) + (mass d p t - μ t)| ≤ D := by
  rcases safe with fresh | fresh | emp | ⟨z,hz⟩
  · simpa [st.fresh h fresh] using st.error t
  · simpa [st.fresh t fresh] using st.error h
  · simpa [mass_zero d t (st.vacant t emp),emp] using st.error h
  let E := fun v => mass d p v - μ v
  let F := fun v => if v = h ∨ v = t then 0 else E v
  have hf : ∀ v, v ≠ z → F v = 0 := by
    intro v hv
    by_cases hvh : v = h
    · simp [F,hvh]
    by_cases hvt : v = t
    · simp [F,hvt]
    by_cases hvc : v ∈ C
    · have h₀ := hz v hvc hvh hvt hv
      simp [F,E,h₀,mass_zero d v (st.vacant v h₀)]
    simp [F,E,st.fresh v hvc]
  have hf' : (∑ v, F v) = F z := by
    exact sum_eq_single_of_mem z (mem_univ _) (fun v _ => hf v)
  have he (v) : E v = (if h = v then E h else 0) +
        (if t = v then E t else 0) + F v := by
    by_cases hvh : v = h
    · subst v
      simp [F,ht.symm]
    by_cases hvt : v = t
    · subst v
      simp [F,ht]
    simp [F,hvh,hvt,Ne.symm hvh,Ne.symm hvt]
  have hsum : ∑ v, E v = 0 := st.zero
  conv_lhs at hsum => arg 2; ext v; rw [he v]
  rw [sum_add_distrib,sum_add_distrib,hf'] at hsum
  simp at hsum
  have hEz : |F z| ≤ D := by
    dsimp [F]
    split
    · exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans (st.error z))
    · exact st.error z
  change |E h + E t| ≤ D
  rw [eq_neg_of_add_eq_zero_left hsum,abs_neg]
  exact hEz

omit [Fintype I] [DecidableEq I] in
theorem move_total (μ : V → ℝ) (h t : V) (q : ℝ) :
    ∑ v, move μ h t q v = ∑ v, μ v := by
  simp [move,sum_add_distrib, sum_sub_distrib]

theorem State.step (st : State D d μ p C) (ht : h ≠ t) (hd : ∀ i, d i ≤ D)
    (safe : Safe μ C h t) (hq : 0 < q) (hx : q ≤ μ h) :
    ∃ T ⊆ univ.filter (fun i => p i = h),
      |(∑ i ∈ T, d i) - q| ≤ D ∧ State D d (move μ h t q) (relocate p T t) (insert t (insert h C)) := by
  have hm : ∑ i ∈ univ.filter (fun i => p i = h), d i =
      μ h + (mass d p h - μ h) := by simp [mass,sum_filter]
  obtain ⟨T,hT,hall,hq',ha,hb⟩ := transfer hd _ (st.error h) (st.error t)
    (st.pair ht safe) hm hq hx
  refine ⟨T,hT,hq',?_,?_,?_,?_,?_⟩
  · rw [mass_move d p T h t hT]
    intro v hv
    simp only [mem_insert,not_or] at hv
    simp [move,Ne.symm hv.1,Ne.symm hv.2.1,st.fresh v hv.2.2]
  · intro v
    by_cases hv : h = v
    · subst v
      simp [move,ht.symm,hx]
    simp [move,hv]
    split <;> linarith [st.nonneg v]
  · intro v hv i
    by_cases htv : t = v
    · subst v
      simp [move,ht] at hv
      linarith [st.nonneg t]
    by_cases hi : i ∈ T
    · simp [relocate,hi,htv]
    simp only [relocate,hi,if_false]
    by_cases hhv : h = v
    · subst v
      simp [move,htv] at hv
      intro hh
      apply hi
      rw [hall (by linarith)]
      exact mem_filter.mpr ⟨mem_univ _,hh⟩
    exact st.vacant v (by simpa [move,htv,hhv] using hv) i
  · rw [mass_move d p T h t hT]
    intro v
    by_cases hv : h = v
    · subst v
      simp only [move,ht.symm,if_false,if_true]
      convert ha using 2
      ring
    by_cases hv' : t = v
    · subst v
      simp only [move,ht,if_false,if_true]
      convert hb using 2
      ring
    simpa [move,hv,hv'] using st.error v
  · rw [mass_move d p T h t hT,sum_sub_distrib,move_total,move_total,
      ←sum_sub_distrib]
    exact st.zero

/-- A reverse order on positive arcs.  The initial masses, the order,
and all tests use only the instance, without any integral choices. -/
inductive Sweep (tail head : A → V) (x : A → ℝ) (s : V) :
    List A → (V → ℝ) → Finset V → Prop
  | done (μ : V → ℝ) (C : Finset V) (terminal : ∀ v, v ≠ s → μ v = 0) :
      Sweep tail head x s [] μ C
  | next {μ : V → ℝ} {C : Finset V} {a : A} {as : List A}
      (pos : 0 < x a) (enough : x a ≤ μ (head a))
      (safe : Safe μ C (head a) (tail a))
      (rest : Sweep tail head x s as (move μ (head a) (tail a) (x a))
        (insert (tail a) (insert (head a) C))) :
      Sweep tail head x s (a :: as) μ C

variable {tail head : A → V} {x : A → ℝ} {s : V} {as : List A}

/-- A partial sweep constructs integer unit flows on exactly the processed
part of the graph, with discrepancies controlled on its listed arcs. -/
theorem Sweep.flows (sw : Sweep tail head x s as μ C) (hn : as.Nodup)
    (dag : IsRankedDAG tail head) (st : State D d μ p C) (hd : ∀ i, d i ≤ D) :
    ∃ f : I → A → ℤ, (∀ i a, 0 ≤ f i a) ∧
      (∀ i a, a ∉ as → f i a = 0) ∧
      (∀ i v, div tail head (f i) v = endpointBalance s (p i) 1 v) ∧
      (∀ a ∈ as, |(∑ i, d i * (f i a : ℝ)) - x a| ≤ D) := by
  induction sw generalizing p with
  | done μ C hμ =>
    refine ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ _ _ => rfl,?_,by simp⟩
    intro i v
    have hip : p i = s := by
      by_contra hi
      exact st.vacant (p i) (hμ _ hi) i rfl
    simp [div,hip,endpointBalance]
  | @next μ C a as pos enough safe rest ih =>
    have ht : head a ≠ tail a := by
      obtain ⟨r,hr⟩ := dag
      exact (ne_of_lt (hr a)).symm ∘ congrArg r
    obtain ⟨T,hT,he,st'⟩ := st.step ht hd safe pos enough
    obtain ⟨hna,hns⟩ := List.nodup_cons.mp hn
    obtain ⟨f,hf,hz,hv,hb⟩ := ih hns st'
    refine ⟨fun i => addOnArc (f i) a (if i ∈ T then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro i b
      simp only [addOnArc]
      split_ifs <;> linarith [hf i b]
    · intro i b h
      simp only [List.mem_cons,not_or] at h
      simp [addOnArc,h.1,hz i b h.2]
    · intro i v
      rw [div_addOnArc,hv]
      by_cases hi : i ∈ T
      · have hp := (mem_filter.mp (hT hi)).2
        simp only [relocate,hi,if_true,hp,forward_arc_delta]
        rw [add_comm]
        exact endpointBalance_trans s (tail a) (head a) v
      · simp [relocate,hi]
    · intro b h
      rcases List.mem_cons.mp h with h|h
      · subst b
        have hf' (i) := hz i a hna
        simpa [addOnArc,hf',← sum_filter] using he
      · have hba : b ≠ a := by
          intro eq
          exact hna (eq ▸ h)
        simpa [addOnArc,hba] using hb b h

omit [Fintype V] [Fintype A] [DecidableEq A] in
theorem Sweep.positive (sw : Sweep tail head x s as μ C) :
    ∀ e ∈ as, 0 < x e := by
  induction sw with
  | done => simp
  | next pos _ _ _ ih => exact List.forall_mem_cons.mpr ⟨pos,ih⟩

/-- A checkable structural sufficient condition for discrepancy at most D.
This works for arbitrary finite labels and even repeated destinations. -/
theorem supported_routing_of_sweep (dag : IsRankedDAG tail head)
    (ht : ∀ i, p i ≠ s) (hD : 0 ≤ D)
    (hd : ∀ i, 0 < d i ∧ d i ≤ D)
    (sw : Sweep tail head x s as (mass d p) ∅) (hn : as.Nodup)
    (hx : ∀ a, a ∉ as → x a = 0) :
    ∃ r : Routing tail head s p,
      (∀ i a, x a = 0 → (r i).flow a = 0) ∧
      ∀ a, |routingLoad tail head d r a - x a| ≤ D := by
  have initial : State D d (mass d p) p ∅ := by
    refine ⟨fun _ _ => rfl,?_,?_,by simp [hD],by simp⟩
    · intro v
      exact sum_nonneg fun i _ => by split; exacts [(hd i).1.le,le_rfl]
    · intro v hzero i hi
      have hpos : 0 < mass d p v := by
        unfold mass
        apply sum_pos' _ ⟨i,mem_univ _,by simpa [hi] using (hd i).1⟩
        intro j _
        split; exacts [(hd j).1.le,le_rfl]
      exact hpos.ne' hzero
  obtain ⟨f,hf,hz,hv,hb⟩ := sw.flows hn dag initial (fun i => (hd i).2)
  choose r hr using fun i => exists_directedPath_eq_integerUnitFlow tail head
    (ht i) dag (f i) (hf i) (hv i)
  refine ⟨r,fun i a he => ?_,fun a => ?_⟩
  · rw [← hr]
    exact hz i a (fun ha => (sw.positive a ha).ne' he)
  simp only [routingLoad,←hr]
  by_cases ha : a ∈ as
  · exact hb a ha
  · simp [fun i => hz i a ha,hx a ha,hD]

theorem routing_of_sweep (dag : IsRankedDAG tail head)
    (ht : ∀ i, p i ≠ s) (hD : 0 ≤ D)
    (hd : ∀ i, 0 < d i ∧ d i ≤ D)
    (sw : Sweep tail head x s as (mass d p) ∅) (hn : as.Nodup)
    (hx : ∀ a, a ∉ as → x a = 0) :
    ∃ r : Routing tail head s p, ∀ a, |routingLoad tail head d r a - x a| ≤ D := by
  obtain ⟨r,_,h⟩ := supported_routing_of_sweep dag ht hD hd sw hn hx
  exact ⟨r,h⟩

end Msverify.K3.Independent
