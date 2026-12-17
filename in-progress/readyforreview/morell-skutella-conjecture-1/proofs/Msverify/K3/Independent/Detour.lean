/- Path segments and bypasses in a ranked DAG. -/
import Msverify.K3.Independent.Trim
import Msverify.K3.Q2.Endpoint

namespace Msverify.K3.Detour

open Finset Frontier Omit Q2.Endpoint

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s t u v : V} {ρ : V → ℕ} {C : Finset V} {e k : A}

omit [Fintype A] [DecidableEq A] in
theorem ranked (hg : IsRankedDAG tail head) (init : ∀ e, head e ∈ C → tail e ∈ C)
    (v : V) : ∃ ρ : V → ℕ, (∀ e, ρ (tail e) < ρ (head e)) ∧
      (∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b) ∧ ∀ w, ρ w = ρ v → w = v := by
  obtain ⟨r,hr⟩ := hg
  let T := univ.sup r + 1
  let l (w : V) := if w ∈ C then r w else r w + T
  have ht (w) : r w < T := Nat.lt_succ_of_le (le_sup (f := r) (mem_univ w))
  have hc (a) (ha : a ∈ C) (b) (hb : b ∉ C) : l a < l b := by
    simp only [l,if_pos ha,if_neg hb]
    have := ht a
    omega
  have hm (a) : l (tail a) < l (head a) := by
    by_cases h : head a ∈ C
    · simpa [l,h,init a h] using hr a
    by_cases h' : tail a ∈ C
    · exact hc _ h' _ h
    simpa [l,h,h'] using hr a
  let ρ (w : V) := 2*l w + if w = v then 0 else 1
  have inc (a b) (h : l a < l b) : ρ a < ρ b := by
    unfold ρ
    split_ifs <;> omega
  refine ⟨ρ,fun e => inc _ _ (hm e),fun a ha b hb => inc _ _ (hc a ha b hb),?_⟩
  intro w hw
  by_contra h
  simp [ρ,h] at hw
  omega

def before (ρ : V → ℕ) (v : V) := univ.filter fun a => ρ a < ρ v

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem initial (hr : ∀ a, ρ (tail a) < ρ (head a)) (v : V) (a : A)
    (ha : head a ∈ before ρ v) : tail a ∈ before ρ v := by
  simp only [before,mem_filter,mem_univ,true_and] at ha ⊢
  exact (hr a).trans ha

theorem start (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (he : p.flow e = 1) : ρ s ≤ ρ (tail e) := by
  let S := univ.filter fun w => ρ w ≤ ρ (tail e)
  have hm : e ∈ outCut tail head S := by simp [S,outCut,hr e]
  have hn : inCut tail head S = ∅ := by
    ext i
    simp [S,inCut]
    have := hr i
    omega
  have hh := single_le_sum (f := p.flow) (fun i _ => p.flow_nonneg i) hm
  have ht := crossing_identity tail head p.flow S
  simp_rw [p.div_flow] at ht
  rw [sum_endpointBalance,hn,sum_empty] at ht
  by_contra hs
  rw [if_neg (show s ∉ S by simpa [S] using hs)] at ht
  split at ht <;> omega

theorem arranged (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (he : p.flow e = 1) (hk : p.flow k = 1) (hne : e ≠ k) :
    ρ (head e) ≤ ρ (tail k) ∨ ρ (head k) ≤ ρ (tail e) := by
  have hb := comparable_of_supported_path (N := p.flow) ⟨ρ,hr⟩ p
    (fun i hi => by rw [(p.flow_eq_one_iff_mem i).mpr hi]; decide)
    ((p.flow_eq_one_iff_mem e).mp he) ((p.flow_eq_one_iff_mem k).mp hk) hne
  exact hb.imp (rank_mono ρ hr) (rank_mono ρ hr)

theorem apart (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (hv : v ∈ s :: p.arcs.map head) (he : p.flow e = 1) :
    ρ (head e) ≤ ρ v ∨ ρ v ≤ ρ (tail e) := by
  rcases List.mem_cons.mp hv with rfl|hv
  · exact Or.inr (start hr p he)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  by_cases h : e = k
  · exact Or.inl (by rw [h])
  rcases arranged hr p he ((p.flow_eq_one_iff_mem k).mpr hk) h with h'|h'
  · exact Or.inl (h'.trans (hr k).le)
  exact Or.inr h'

theorem prefix_div (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (hv : v ∈ s :: p.arcs.map head) (w : V) :
    div tail head (early tail (before ρ v) p.flow) w = endpointBalance s v 1 w := by
  rcases List.mem_cons.mp hv with rfl|hv
  · have he : early tail (before ρ v) p.flow = 0 := by
      ext a
      rcases p.flow_eq_zero_or_one a with h|h
      · simp [early,h]
      simp [early,before,(start hr p h).not_gt]
    rw [he]
    simp [div,endpointBalance]
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  have hp := (p.flow_eq_one_iff_mem k).mpr hk
  exact early_path (initial hr (head k)) (by simpa [before] using (start hr p hp).trans_lt (hr k))
    (by simpa [before,not_lt] using head_le hr p hp) p
    (show k ∈ outCut tail head (before ρ (head k)) by simp [outCut,before,hr k]) hp w

theorem branch (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (hv : tail e ∈ s :: p.arcs.map head) (hne : head e ≠ s) :
    ∃ q : DirectedPath tail head s (head e),
      q.flow e = 1 ∧ ∀ a, a ≠ e → q.flow a =
        if ρ (tail a) < ρ (tail e) then p.flow a else 0 := by
  let L := early tail (before ρ (tail e)) p.flow
  let F (a : A) := L a + if a = e then (1:ℤ) else 0
  have nn (a : A) : 0 ≤ F a := by
    have := p.flow_nonneg a
    unfold F L early
    split_ifs <;> omega
  have hd (w : V) : div tail head F w = endpointBalance s (head e) 1 w := by
    have hh : div tail head F w = div tail head L w + endpointBalance (tail e) (head e) 1 w := by
      simp only [F,div,sum_add_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,
        endpointBalance]
      simp only [eq_comm]
      ring
    rw [hh,show div tail head L w = _ from prefix_div hr p hv w]
    unfold endpointBalance
    ring
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head hne ⟨ρ,hr⟩ F nn hd
  exact ⟨q,by simp [← hq,F,L,early,before],fun a h => by simp [← hq,F,L,early,before,h]⟩

/-- Switch at the head of a shared arc and retain the original suffix. -/
theorem change (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (q : DirectedPath tail head s u) (he : p.flow e = 1) (hq : q.flow e = 1)
    (hne : t ≠ s) :
    ∃ r : DirectedPath tail head s t, ∀ a, r.flow a =
      if ρ (tail a) < ρ (head e) then q.flow a else p.flow a := by
  let S := before ρ (head e)
  let F a := early tail S q.flow a + (p.flow a - early tail S p.flow a)
  have hf (a) : F a = if ρ (tail a) < ρ (head e) then q.flow a else p.flow a := by
    simp only [F,early,S,before,mem_filter,mem_univ,true_and]
    split <;> ring
  have hd (w) : div tail head F w = endpointBalance s t 1 w := by
    have hh : div tail head F w = div tail head (early tail S q.flow) w +
        (div tail head p.flow w - div tail head (early tail S p.flow) w) := by
      simp only [div,F,sum_add_distrib,sum_sub_distrib]
      ring
    have hm {z} (r : DirectedPath tail head s z) (h : r.flow e = 1) :
        div tail head (early tail S r.flow) w = endpointBalance s (head e) 1 w :=
      prefix_div hr r (List.mem_cons_of_mem _ (List.mem_map_of_mem
        (f := head) ((r.flow_eq_one_iff_mem _).mp h))) w
    rw [hh,hm q hq,hm p he,p.div_flow]
    ring
  obtain ⟨r,hr'⟩ := exists_directedPath_eq_integerUnitFlow tail head hne ⟨ρ,hr⟩ F
    (fun a => by rw [hf]; split; exact q.flow_nonneg _; exact p.flow_nonneg _) hd
  exact ⟨r,fun a => (hr' a).symm.trans (hf a)⟩

theorem segment (hr : ∀ a, ρ (tail a) < ρ (head a)) (p : DirectedPath tail head s t)
    (q : DirectedPath tail head s u) (he : p.flow e = 1) (hq : q.flow e = 1)
    (hk : p.flow k = 1) (hqk : q.flow k = 1) (he' : ρ (head e) < ρ v)
    (hk' : ρ v ≤ ρ (tail k)) (hv : v ∉ s :: q.arcs.map head) (hne : t ≠ s) :
    ∃ r : DirectedPath tail head s t, v ∉ s :: r.arcs.map head ∧
    ∀ a, r.flow a = if ρ (head e) ≤ ρ (tail a) ∧ ρ (tail a) < ρ (head k)
      then q.flow a else p.flow a := by
  obtain ⟨w,hw⟩ := change hr p q hk hqk hne
  have hwe : w.flow e = 1 := by
    rw [hw,if_pos ((hr e).trans (he'.trans (hk'.trans_lt (hr k)))),hq]
  obtain ⟨r,hr'⟩ := change hr w p hwe he hne
  have eq (a) : r.flow a = if ρ (head e) ≤ ρ (tail a) ∧ ρ (tail a) < ρ (head k)
      then q.flow a else p.flow a := by
    rw [hr',hw]
    split_ifs <;> first | rfl | omega
  refine ⟨r,?_,eq⟩
  intro hx
  apply hv
  rcases List.mem_cons.mp hx with h|h
  · exact List.mem_cons.mpr (Or.inl h)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have ha' := (r.flow_eq_one_iff_mem a).mpr ha
  rw [eq] at ha'
  split at ha'
  · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
      ((q.flow_eq_one_iff_mem _).mp ha'))
  have hne' : a ≠ e := by rintro rfl; omega
  have := arranged hr p ha' he hne'
  have := hr a
  have := hr e
  have := hr k
  omega

end Msverify.K3.Detour
