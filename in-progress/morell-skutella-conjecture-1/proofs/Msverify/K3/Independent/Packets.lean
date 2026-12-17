/- A common finite sample space for all three flow decompositions. -/
import Msverify.K3.Independent.Detour
import Msverify.Foundations.K3Decomposition

namespace Msverify.K3.Packets

open Finset Omit Detour

variable {V A Ω : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

abbrev Index (I : K3Instance tail head) :=
  Σ i : Fin 3, DirectedPath tail head I.source (I.terminal i)

structure Data (X : K3FractionalFlow tail head I) (Ω : Type*) [Fintype Ω] where
  value : Ω → ℝ
  label : Ω → Fin 3
  path : ∀ i, DirectedPath tail head I.source (I.terminal (label i))
  positive : ∀ i, 0 < value i
  atLabel : ∀ j, (∑ i, if label i = j then value i else 0) = I.demand j
  atArc : ∀ e, (∑ i, if (path i).flow e = 1 then value i else 0) = X.aggregate e

theorem restrict_sum {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (F : α → ℝ) (hz : ∀ a, w a = 0 → F a = 0) :
    ∑ a : {a // 0 < w a}, F a.val = ∑ a, F a := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => 0 < w a) F]
  have zero : ∑ a : {a // ¬ 0 < w a}, F a.val = 0 :=
    sum_eq_zero fun a _ => hz a.val ((not_lt.mp a.property).antisymm (hw a.val))
  rw [zero,add_zero]

theorem data (X : K3FractionalFlow tail head I) :
    ∃ w : Index I → ℝ, Nonempty (Data X {i // 0 < w i}) := by
  classical
  choose w hn ht hm using X.pathDecomposition tail head
  let y (i : Index I) := w i.1 i.2
  have hy (i : Index I) : 0 ≤ y i := hn _ _
  refine ⟨y,⟨fun i => y i.val,fun i => i.val.1,fun i => i.val.2,
    fun i => i.property,?_,?_⟩⟩
  · intro j
    let F (i : Index I) := if i.1 = j then y i else 0
    rw [restrict_sum y hy F (by intro i hi; simp [F,hi]),Fintype.sum_sigma]
    simp only [F,y,← ite_sum_zero,ht,sum_ite_eq',mem_univ,if_true]
  intro e
  let F (i : Index I) := if i.2.flow e = 1 then y i else 0
  rw [restrict_sum y hy F (by intro i hi; simp [F,hi]),Fintype.sum_sigma,
    K3FractionalFlow.aggregate]
  refine sum_congr rfl (fun j _ => ?_)
  rw [hm]
  refine sum_congr rfl (fun p _ => ?_)
  rcases p.flow_eq_zero_or_one e with he|he <;> simp [F,y,he]

variable [Fintype Ω]

def Data.event (D : Data X Ω) (e : A) := univ.filter fun i => (D.path i).flow e = 1

def Data.target (D : Data X Ω) (j : Fin 3) := univ.filter fun i => D.label i = j

omit [Fintype V] in
theorem Data.event_sum (D : Data X Ω) (e : A) :
    ∑ i ∈ D.event e, D.value i = X.aggregate e := by
  rw [event,sum_filter,D.atArc]

omit [Fintype V] in
theorem Data.target_sum (D : Data X Ω) (j : Fin 3) :
    ∑ i ∈ D.target j, D.value i = I.demand j := by
  rw [target,sum_filter,D.atLabel]

omit [Fintype V] in
theorem Data.nonempty (D : Data X Ω) (j : Fin 3) : (D.target j).Nonempty := by
  by_contra h
  have hh := D.target_sum j
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
  exact (I.demand_pos j).ne hh

omit [Fintype V] in
theorem Data.disjoint (D : Data X Ω) {j k : Fin 3} (h : j ≠ k) :
    Disjoint (D.target j) (D.target k) := by
  exact disjoint_left.mpr fun _ hj hk =>
    h ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2)


omit [Fintype V] in
theorem Data.total (D : Data X Ω) (he : I.d1 = I.d2) :
    ∑ i, D.value i = 2*I.d2+I.d3 := by
  have hs : (∑ j, ∑ i ∈ D.target j, D.value i) = ∑ i, D.value i := by
    simp only [target,sum_filter]
    rw [sum_comm]
    simp
  rw [← hs]
  simp_rw [D.target_sum]
  rw [Fin.sum_univ_three]
  change I.d1 + I.d2 + I.d3 = _
  rw [he,two_mul]

end Msverify.K3.Packets
