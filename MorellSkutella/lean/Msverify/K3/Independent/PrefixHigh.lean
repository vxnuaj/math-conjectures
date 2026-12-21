/- Every large internal arc is forced on a guide using the selected exit. -/
import Msverify.K3.Independent.Ahead
import Msverify.K3.Independent.EligibleFrontier

namespace Msverify.K3.Detour

open Finset Frontier Omit

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b a : ℝ}
  {C : Finset V} {H g : A} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {P : DirectedPath tail head I.source (I.terminal 2)}

theorem major (h : BluePrefix.Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) :
    ∃ q : DirectedPath tail head s u,
      Supported x q ∧ ∀ e, D+b ≤ x e → q.flow e = 1 := by
  let L (e : A) : ℤ := if D+b ≤ x e then 1 else 0
  let U (e : A) : ExtendedUpper := if 0 < x e then none else some 0
  have hp := add_pos h.pos h.bp
  have vl : ExtendedBoundsValid L U := by
    intro e
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn
    by_cases he : 0 < x e
    · simp [U,he] at hn
    simp [U,he] at hn
    simp [L,show ¬D+b ≤ x e from fun hh => he (hp.trans_le hh),← hn]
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
    obtain ⟨m,hm,hmD,_,_,eq⟩ := h.cut S
    have hz := sum_eq_zero (s := outCut tail head S) fun e he =>
      (not_lt.mp (ho e he)).antisymm (h.nn e)
    rw [crossing_identity,hz] at eq
    have hi := sum_nonneg (s := inCut tail head S) (fun e _ => h.nn e)
    have hl : (∑ e ∈ inCut tail head S, (L e : ℝ)) * (D+b) ≤
        ∑ e ∈ inCut tail head S, x e := by
      rw [sum_mul]
      refine sum_le_sum (fun e _ => ?_)
      unfold L
      split <;> push_cast <;> linarith [h.nn e]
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
  refine ⟨q,fun e he => ?_,fun e ha => ?_⟩
  · by_contra hn
    have hh := (hy e).2 0 (if_neg hn)
    rw [hq,he] at hh
    omega
  exact (q.flow_le_one e).antisymm (by simpa [L,ha,hq] using (hy e).1)

theorem ahead_of_cover (h : Obstruction X C H g)
    (hp : Covers X.aggregate (I.d2+I.d3) P) (hh : P.flow H = 1) : Ahead X C H P := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hin := h.trim_input h.crossing h.positive
  obtain ⟨q,hq,hlarge⟩ := major hin I.dag (h.ne hH)
  have hqH : q.flow H = 1 := hlarge H (by simpa [trim,h.left] using h.high.le)
  obtain ⟨ρ,hr,ho,_⟩ := ranked I.dag h.init (tail g)
  obtain ⟨r,hr'⟩ := change hr P q hh hqH (I.terminal_ne_source 2)
  have hs : Supported X.aggregate r := by
    intro e he
    rw [hr'] at he
    split at he
    · exact (hq e he).trans_le ((trim_le X C H g e).2.1.trans (trim_le X C H g e).2.2)
    exact hp.1 e he
  refine ⟨hp.1,hh,fun e he hx => hp.2 r hs e ?_ hx⟩
  rw [hr',if_pos (ho _ (h.init e he) _ h.right)]
  exact hlarge e (by simpa [trim,h.init e he,he] using hx)

end Msverify.K3.Detour
