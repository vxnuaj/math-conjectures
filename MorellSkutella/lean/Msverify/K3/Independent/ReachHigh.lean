/- Once one heavy destination has a supported continuation to the light
destination, every large arc is eligible for a covering path. -/
import Msverify.K3.Independent.Detour
import Msverify.K3.Independent.Depth

namespace Msverify.K3.Detour

open Finset Frontier Omit Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s t u v : V} {ρ : V → ℕ} {C : Finset V} {e k : A}
  {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {x : A → ℝ} {P : DirectedPath tail head I.source (I.terminal 2)}

theorem closed_suffix (hg : IsRankedDAG tail head) (p : DirectedPath tail head s t)
    (hp : Supported x p) (hv : v ∈ s :: p.arcs.map head)
    (S : Finset V) (ho : ∀ e ∈ outCut tail head S, ¬0 < x e)
    (h : v ∈ S) : t ∈ S := by
  obtain ⟨r,hr⟩ := hg
  let L := early tail (before r v) p.flow
  let F (a : A) := p.flow a - L a
  have hd (w) : div tail head F w = endpointBalance v t 1 w := by
    have hh : div tail head F w = div tail head p.flow w - div tail head L w := by
      simp only [div,F,sum_sub_distrib]
      ring
    rw [hh,p.div_flow,show div tail head L w = _ from prefix_div hr p hv w]
    unfold endpointBalance
    ring
  have hz : ∑ a ∈ outCut tail head S, F a = 0 := by
    refine sum_eq_zero (fun a ha => ?_)
    have h0 := (p.flow_eq_zero_or_one a).resolve_right (fun h1 => ho a ha (hp a h1))
    simp [F,L,early,h0]
  have hi : 0 ≤ ∑ a ∈ inCut tail head S, F a := by
    refine sum_nonneg (fun a _ => ?_)
    unfold F L early
    have := p.flow_nonneg a
    split <;> omega
  have he := crossing_identity tail head F S
  simp_rw [hd] at he
  rw [hz,sum_endpointBalance,if_pos h] at he
  by_contra hn
  rw [if_neg hn] at he
  omega

def AllHigh (X : K3FractionalFlow tail head I)
    (p : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  Supported X.aggregate p ∧ ∀ a, I.d2+I.d3 ≤ X.aggregate a → p.flow a = 1

omit [Fintype V] in
theorem AllHigh.cover (h : AllHigh X P) : Covers X.aggregate (I.d2+I.d3) P :=
  ⟨h.1,fun _ _ a _ ha => h.2 a ha⟩

theorem all_high (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hv : I.terminal 0 ∈ I.source :: P.arcs.map head ∨
      I.terminal 1 ∈ I.source :: P.arcs.map head) : AllHigh X P := by
  refine ⟨hp.1,fun a ha => ?_⟩
  let L (e : A) : ℤ := if e = a then 1 else 0
  let U (e : A) : ExtendedUpper := if 0 < X.aggregate e then none else some 0
  have vl : ExtendedBoundsValid L U := by
    intro e
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn
    by_cases h : 0 < X.aggregate e
    · simp [U,h] at hn
    have hne : e ≠ a := fun heq => h (heq.symm ▸ ((add_pos I.d2_pos I.d3_pos).trans_le ha))
    simp [U,h] at hn
    simp [L,hne,← hn]
  have cut : ExtendedHoffmanCutCondition tail head L U
      (endpointBalance I.source (I.terminal 2) 1) := by
    intro S
    by_cases h : ∃ e ∈ outCut tail head S, 0 < X.aggregate e
    · obtain ⟨e,he',hx'⟩ := h
      exact Or.inl ⟨e,he',if_pos hx'⟩
    right
    have ho (e) (he' : e ∈ outCut tail head S) : ¬0 < X.aggregate e :=
      fun hn => h ⟨e,he',hn⟩
    have zero : ∑ e ∈ outCut tail head S, (U e).getD 0 = 0 :=
      sum_eq_zero fun e he' => by simp [U,ho e he']
    rw [zero,sum_endpointBalance]
    have hz := sum_eq_zero (s := outCut tail head S) fun e he' =>
      (not_lt.mp (ho e he')).antisymm ((X.isFractional tail head).1 e)
    have hi := sum_nonneg (s := inCut tail head S)
      (fun e _ => (X.isFractional tail head).1 e)
    have eq := X.aggregate_cut_identity S
    rw [hz,he] at eq
    have hs := closed_suffix I.dag P hp.1 (List.mem_cons_self ..) S ho
    have ht : I.terminal 0 ∉ S ∨ I.terminal 1 ∉ S ∨ I.terminal 2 ∈ S := by
      by_contra! hn
      rcases hv with hv|hv
      · exact hn.2.2 (closed_suffix I.dag P hp.1 hv S ho hn.1)
      exact hn.2.2 (closed_suffix I.dag P hp.1 hv S ho hn.2.1)
    simp only [L,sum_ite_eq']
    by_cases hi' : a ∈ inCut tail head S
    · have hb := ha.trans (single_le_sum (f := X.aggregate)
        (fun i _ => (X.isFractional tail head).1 i) hi')
      rw [if_pos hi']
      have hm : I.source ∉ S ∧ I.terminal 2 ∈ S := by
        constructor
        · intro hsrc
          rw [if_pos hsrc,if_pos (hs hsrc)] at eq
          split_ifs at eq <;> linarith [I.d2_pos,I.d3_pos]
        by_contra hm
        rw [if_neg hm] at eq
        split_ifs at eq <;> first | linarith [I.d2_pos,I.d3_pos] | tauto
      rw [if_neg hm.1,if_pos hm.2]
    rw [if_neg hi']
    split_ifs <;> first | omega | tauto
  obtain ⟨y,hy,hb⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨q,hq⟩ := exists_directedPath_eq_integerUnitFlow tail head
    (I.terminal_ne_source 2) I.dag y (fun e => (vl e).1.trans (hy e).1) hb
  apply hp.2 q _ a _ ha
  · intro e he'
    by_contra h
    have hh := (hy e).2 0 (if_neg h)
    rw [hq,he'] at hh
    omega
  exact (q.flow_le_one a).antisymm (by simpa [L,hq] using (hy a).1)

end Msverify.K3.Detour
