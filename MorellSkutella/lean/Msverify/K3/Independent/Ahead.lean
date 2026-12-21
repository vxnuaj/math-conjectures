/- Restrict the mandatory large arcs to the prefix of a selected frontier. -/
import Msverify.K3.Independent.ReachHigh
import Msverify.K3.Independent.SuffixBlue

namespace Msverify.K3.Detour

open Finset Frontier Omit Independent.Suffix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {ρ : V → ℕ} {C : Finset V} {H g e k : A}
  {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}


def Ahead (X : K3FractionalFlow tail head I) (C : Finset V) (H : A)
    (P : DirectedPath tail head I.source (I.terminal 2)) : Prop :=
  Supported X.aggregate P ∧ P.flow H = 1 ∧
    ∀ a, head a ∈ C → I.d2+I.d3 ≤ X.aggregate a → P.flow a = 1

omit [Fintype V] in
theorem AllHigh.ahead (hp : AllHigh X P) (h : Split X C H) :
    Ahead X C H P := ⟨hp.1,hp.2 H h.high.le,fun a _ => hp.2 a⟩

theorem Ahead.first_at (h : Obstruction X C H g) (hp : Ahead X C H P)
    (hr : ∀ a, ρ (tail a) < ρ (head a))
    (ho : ∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b)
    {v : V} (ht : v ∈ C) (hv : v ∈ I.source :: P.arcs.map head) :
    ∃ k, P.flow k = 1 ∧ ρ v ≤ ρ (tail k) ∧
      I.d2+I.d3 ≤ trim X C H g k ∧
      ∀ a, P.flow a = 1 → I.d2+I.d3 ≤ X.aggregate a → ρ v ≤ ρ (tail a) →
        ρ (tail k) ≤ ρ (tail a) := by
  have hh := hp.2.1
  have hl := (apart hr P hv hh).resolve_left (not_le.mpr (ho _ ht _ h.right))
  let T := univ.filter fun a => P.flow a = 1 ∧ I.d2+I.d3 ≤ X.aggregate a ∧ ρ v ≤ ρ (tail a)
  have hm : H ∈ T := mem_filter.mpr ⟨mem_univ _,hh,h.high.le,hl⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image T (fun a => ρ (tail a)) ⟨H,hm⟩
  obtain ⟨_,hk',hx,hvk⟩ := mem_filter.mp hk
  refine ⟨k,hk',hvk,?_,fun a hp' ha hl' =>
    hmin a (mem_filter.mpr ⟨mem_univ _,hp',ha,hl'⟩)⟩
  by_cases hn : k = H
  · simpa [trim,hn,h.left] using hx
  have he := (arranged hr P hk' hh hn).resolve_right
    (not_le.mpr ((hmin H hm).trans_lt (hr H)))
  have hc : head k ∈ C := Classical.byContradiction fun hn => he.not_gt (ho _ h.left _ hn)
  simpa [trim,hc,h.init k hc] using hx

theorem Ahead.first_after (h : Obstruction X C H g) (hp : Ahead X C H P)
    (hr : ∀ a, ρ (tail a) < ρ (head a))
    (ho : ∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b)
    (hv : tail g ∈ I.source :: P.arcs.map head) :
    ∃ k, P.flow k = 1 ∧ ρ (tail g) ≤ ρ (tail k) ∧
      I.d2+I.d3 ≤ trim X C H g k ∧
      ∀ a, P.flow a = 1 → I.d2+I.d3 ≤ X.aggregate a → ρ (tail g) ≤ ρ (tail a) →
        ρ (tail k) ≤ ρ (tail a) := by
  exact Ahead.first_at h hp hr ho (mem_filter.mp h.crossing).2.1 hv

end Msverify.K3.Detour
