/- Redirect the crossing arcs whose heads can receive one extra unit. -/
import Msverify.K3.Independent.PoolLength
import Msverify.K3.Independent.SuffixSlotPool
import Msverify.K3.Independent.PrefixDetour

namespace Msverify.K3.Pooled

open Finset Frontier Omit Depth Independent.Suffix.Slots

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {C S : Finset V} {H g : A}
  {P : DirectedPath tail head I.source (I.terminal 2)}

def sink (tail head : A → V) (C S : Finset V) (f : V) (e : A) :=
  if e ∈ outCut tail head C ∧ head e ∉ S then f else head e

omit [Fintype V] in
theorem sink_inside {f : V} (hf : f ∉ C) (a : A) :
    sink tail head C S f a ∈ C ↔ head a ∈ C := by
  unfold sink
  split
  · rename_i hh
    simp [hf,(mem_filter.mp hh.1).2.2]
  rfl

theorem ranked (h : Pool X C H S) : IsRankedDAG tail (sink tail head C S (I.terminal 2)) := by
  obtain ⟨ρ,hr,ho,_⟩ := Detour.ranked I.dag h.init (head H)
  refine ⟨ρ,fun a => ?_⟩
  unfold sink
  split
  · rename_i hh
    exact ho _ (mem_filter.mp hh.1).2.1 _ (h.dest 2)
  exact hr a

omit [Fintype V] in
theorem reroute_sum {M : Type*} [AddCommGroup M] {f : V} (_hf : f ∉ C)
    (init : ∀ a, head a ∈ C → tail a ∈ C) (x : A → M) (T : Finset V) :
    ∑ v ∈ T, div tail (sink tail head C S f) (early tail C x) v =
      (∑ v ∈ T ∩ C, div tail head x v) -
      ∑ a ∈ outCut tail head C, (if sink tail head C S f a ∈ T then x a else 0) := by
  unfold div
  simp only [sum_sub_distrib,sum_fiberwise_eq_sum_filter]
  simp only [outCut,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  have := init a
  simp only [mem_inter,early,sink,outCut,mem_filter,mem_univ,true_and]
  by_cases ht : tail a ∈ C <;> by_cases hh : head a ∈ C <;> simp [ht,hh] at *

theorem data (h : Pool X C H S) :
    Data tail (sink tail head C S (I.terminal 2)) I.source (head H) (I.terminal 2)
      (early tail C X.aggregate) I.d2 I.d3 := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hh := h.input hH (by linarith [h.high,I.d2_pos,I.d3_pos])
  have high := h.high
  have hu := (h.toTight.budget h.toSplit h.inside).2.1.trans_lt h.small
  refine ⟨hh.nn,fun e => by linarith [hh.base.bound I.dag e],I.d3_pos,by linarith,fun T => ?_⟩
  let F := sink tail head C S (I.terminal 2)
  have hf : F H = head H := by simp [F,sink,h.inside]
  have hn (e : A) : 0 ≤ rem X H e := by
    unfold rem
    split
    · subst e
      linarith
    rw [sub_zero]
    exact (X.isFractional tail head).1 e
  have he : ∑ e ∈ outCut tail head C, rem X H e = I.d2 := by
    simp only [rem,sum_sub_distrib,sum_ite_eq',h.total,if_pos hH]
    ring
  let m (e : A) := if F e ∈ T then rem X H e else 0
  have hle (e) (_ : e ∈ outCut tail head C) : m e ≤ rem X H e := by
    unfold m
    split <;> first | exact le_rfl | exact hn e
  refine ⟨∑ e ∈ outCut tail head C, m e,sum_nonneg (fun e _ => ?_),
    (sum_le_sum hle).trans he.le,fun hne => ?_,fun hne => ?_,?_⟩
  · unfold m
    split <;> first | exact le_rfl | exact hn e
  · have hr := h.rich
    rw [sum_filter] at hr
    have hs : (∑ e ∈ outCut tail head C, m e) +
        (∑ e ∈ outCut tail head C, if head e ∉ S then X.aggregate e else 0) ≤ I.d2 := by
      rw [← he,← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      by_cases he' : head e ∉ S
      · have hneq : e ≠ H := fun h' => he' (h' ▸ h.inside)
        have hf' : F e = I.terminal 2 := if_pos ⟨he,he'⟩
        simp [m,hf',hne,rem,hneq,he']
      simpa [he'] using hle e he
    exact lt_sub_iff_add_lt.mpr ((add_lt_add_right hr _).trans_le hs)
  · rw [← he]
    exact sum_lt_sum hle ⟨H,hH,by simp [m,hf,hne,rem,high]⟩
  rw [reroute_sum (h.dest 2) h.init,crossing_identity,X.aggregate_cut_identity]
  have ht (i) : I.terminal i ∉ T ∩ C := by simp [h.dest i]
  have hs : I.source ∈ T ∩ C ↔ I.source ∈ T := by simp [h.src]
  have hm : ∑ e ∈ outCut tail head C, m e =
      (∑ e ∈ outCut tail head C, (if F e ∈ T then X.aggregate e else 0)) -
      (if head H ∈ T then I.d2+I.d3 else 0) := by
    have eq (e) : m e = (if F e ∈ T then X.aggregate e else 0) -
        (if e = H then (if head H ∈ T then I.d2 + I.d3 else 0) else 0) := by
      by_cases he : e = H
      · subst e
        simp [m,rem,hf]
        split <;> ring
      simp [m,rem,he]
    simp only [eq,sum_sub_distrib,sum_ite_eq',if_pos hH]
  rw [if_neg (ht 0),if_neg (ht 1),if_neg (ht 2),h.tied,hm,if_congr hs rfl rfl]
  unfold F
  split_ifs <;> ring


variable {w : V}
theorem restore (h : Pool X C H S) (hw : w ∉ C)
    (p : DirectedPath tail (sink tail head C S (I.terminal 2)) I.source w)
    (hp : Supported (early tail C X.aggregate) p) :
    ∃ g ∈ outCut tail head C, 0 < X.aggregate g ∧
      sink tail head C S (I.terminal 2) g = w ∧ p.flow g = 1 ∧
      ∃ r : DirectedPath tail head I.source (head g),
        Supported (early tail C X.aggregate) r ∧ r.flow = p.flow := by
  let F := sink tail head C S (I.terminal 2)
  have init (a) (ha : F a ∈ C) : tail a ∈ C := h.init a ((sink_inside (h.dest 2) a).mp ha)
  have ht (a) (ha : p.flow a = 1) : tail a ∈ C := by
    by_contra hn
    simpa [early,hn] using hp a ha
  have heq : early tail C p.flow = p.flow := by
    funext e
    rcases p.flow_eq_zero_or_one e with he|he
    · simp [early,he]
    simp [early,ht e he]
  obtain ⟨g,hg,h1⟩ := path_exit init h.src hw p
  have hg' : g ∈ outCut tail head C :=
    mem_filter.mpr ⟨mem_univ _,ht g h1,fun hh =>
      (mem_filter.mp hg).2.2 ((sink_inside (h.dest 2) g).mpr hh)⟩
  have he : F g = w := by
    have eq := early_path init h.src hw p hg h1 w
    rw [heq,p.div_flow] at eq
    by_contra hn
    simp [endpointBalance,Ne.symm hn] at eq
  have unit (v : V) : div tail head p.flow v = endpointBalance I.source (head g) 1 v := by
    have hs := reroute_sum (S := S) (h.dest 2) h.init p.flow {v}
    rw [heq,sum_singleton,sum_eq_single_of_mem g hg',h1] at hs
    · have ho := early_sum h.init p.flow {v}
      rw [heq,sum_singleton,sum_eq_single_of_mem g hg',h1] at ho
      · rw [p.div_flow,show sink tail head C S (I.terminal 2) g = w from he] at hs
        simp only [mem_singleton,endpointBalance] at hs ho ⊢
        simp only [eq_comm (a := w) (b := v)] at hs
        simp only [eq_comm (a := head g) (b := v)] at ho
        omega
      intro e he' hne
      suffices hz : p.flow e = 0 by simp [hz]
      have hle := sum_le_sum_of_subset_of_nonneg (f := p.flow)
        (show ({e,g} : Finset A) ⊆ outCut tail F C from
          insert_subset (by simpa [outCut,F,sink_inside (h.dest 2)] using he')
            (singleton_subset_iff.mpr hg))
        (fun e _ _ => p.flow_nonneg e)
      rw [sum_pair hne,h1,path_sum init h.src hw p] at hle
      have := p.flow_nonneg e
      omega
    intro e he' hne
    suffices hz : p.flow e = 0 by simp [hz]
    have hle := sum_le_sum_of_subset_of_nonneg (f := p.flow)
      (show ({e,g} : Finset A) ⊆ outCut tail F C from
        insert_subset (by simpa [outCut,F,sink_inside (h.dest 2)] using he')
          (singleton_subset_iff.mpr hg))
      (fun e _ _ => p.flow_nonneg e)
    rw [sum_pair hne,h1,path_sum init h.src hw p] at hle
    have := p.flow_nonneg e
    omega
  obtain ⟨r,hr⟩ := exists_directedPath_eq_integerUnitFlow tail head (h.ne hg')
    I.dag p.flow p.flow_nonneg unit
  refine ⟨g,hg',by simpa [early,ht g h1] using hp g h1,he,h1,r,?_,(funext hr).symm⟩
  intro a ha
  exact hp a (by rwa [hr])

theorem blocked (h : Pool X C H S) (N : A → ℤ) :
    ¬BluePrefix.Realizes tail (sink tail head C S (I.terminal 2))
      I.source (head H) (I.terminal 2) (early tail C X.aggregate) I.d2 I.d3 N := by
  rintro ⟨p,q,r,hp,hq,hr,he⟩
  have heavy (p : DirectedPath tail (sink tail head C S (I.terminal 2)) I.source (head H))
      (hp : Supported (early tail C X.aggregate) p) :
      ∃ p' : DirectedPath tail head I.source (head H),
        Supported (early tail C X.aggregate) p' ∧ p'.flow = p.flow := by
    obtain ⟨g,hg,_,he,_,p',hp',hf⟩ := restore h h.right p hp
    have ht : head g = head H := by
      unfold sink at he
      split at he
      · exact (h.outside (he.symm ▸ h.inside)).elim
      exact he
    generalize p.flow = y at hf ⊢
    rw [← ht]
    exact ⟨p',hp',hf⟩
  obtain ⟨p',hp',ep⟩ := heavy p hp
  obtain ⟨q',hq',eq⟩ := heavy q hq
  obtain ⟨g,hg,hx,ht,_,r',hr',er⟩ := restore h (h.dest 2) r hr
  have hn : head g ∉ S := by
    intro hin
    simp [sink,hin] at ht
    exact h.outside (ht ▸ hin)
  apply (h.obstruction g hg hx hn).noBlue
  exact ⟨p',q',r',hp',hq',hr',fun e => by rw [ep,eq,er]; exact (he e).2⟩

end Msverify.K3.Pooled
