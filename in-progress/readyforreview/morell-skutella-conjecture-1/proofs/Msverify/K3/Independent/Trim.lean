/- A prescribed pair of positive exits suffice in the two-heavy prefix. -/
import Msverify.K3.Independent.FrontierSplice
import Msverify.K3.Independent.BluePrefix

namespace Msverify.K3.Frontier

open Omit Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H g : A}

noncomputable def trim (X : K3FractionalFlow tail head I) (C : Finset V) (H g e : A) : ℝ :=
  if tail e ∈ C ∧ (head e ∈ C ∨ e = H ∨ e = g) then X.aggregate e else 0

def receiver (tail head : A → V) (H g e : A) := if e = H ∨ e = g then head e else tail e

omit [Fintype V] in
theorem trim_sum (X : K3FractionalFlow tail head I) (H g : A)
    (init : ∀ e, head e ∈ C → tail e ∈ C) (S : Finset V) :
    ∑ v ∈ S, div tail head (trim X C H g) v =
      (∑ v ∈ S ∩ C, div tail head X.aggregate v) -
      ∑ e ∈ outCut tail head C, (if receiver tail head H g e ∈ S then X.aggregate e else 0) := by
  unfold div
  simp only [sum_sub_distrib,sum_fiberwise_eq_sum_filter]
  simp only [outCut,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  have := init a
  simp only [mem_inter,trim,receiver]
  by_cases ht : tail a ∈ C <;> by_cases hh : head a ∈ C <;>
    by_cases he : a = H ∨ a = g <;> simp [he,ht,hh] at *

omit [Fintype V] in
theorem trim_le (X : K3FractionalFlow tail head I) (C : Finset V) (H g e : A) :
    0 ≤ trim X C H g e ∧ trim X C H g e ≤ early tail C X.aggregate e ∧
    early tail C X.aggregate e ≤ X.aggregate e := by
  have := (X.isFractional tail head).1 e
  unfold trim early
  split_ifs <;> grind

theorem Split.small_cross (h : Split X C H) {e : A} (he : e ∈ outCut tail head C)
    (hne : e ≠ H) : X.aggregate e < I.d2 := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hu := sum_le_sum_of_subset_of_nonneg (f := X.aggregate)
    (show ({e,H} : Finset A) ⊆ outCut tail head C from
      insert_subset he (singleton_subset_iff.mpr hH))
    (fun a _ _ => (X.isFractional tail head).1 a)
  rw [sum_pair hne,h.total] at hu
  linarith [h.high]

theorem Split.trim_input (h : Split X C H) (ha : g ∈ outCut tail head C)
    (hp : 0 < X.aggregate g) :
    BluePrefix.Input tail head I.source (head H) (head g)
      (trim X C H g) I.d2 I.d3 (I.d2-I.d3) := by
  apply BluePrefix.full
  refine ⟨fun e => (trim_le X C H g e).1,I.d3_pos,I.d3_le_d2,fun S => ?_⟩
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hn (e : A) : 0 ≤ rem X H e := by
    unfold rem
    split
    · subst e
      exact (sub_pos.mpr h.high).le
    rw [sub_zero]
    exact (X.isFractional tail head).1 e
  have he : ∑ e ∈ outCut tail head C, rem X H e = I.d2 := by
    simp only [rem,sum_sub_distrib,sum_ite_eq',h.total,if_pos hH]
    ring
  let m (e : A) := if receiver tail head H g e ∈ S then rem X H e else 0
  have hle (e) (_ : e ∈ outCut tail head C) : m e ≤ rem X H e := by
    unfold m
    split <;> first | exact le_rfl | exact hn e
  refine ⟨∑ e ∈ outCut tail head C, m e,sum_nonneg (fun e _ => ?_),
    (sum_le_sum hle).trans he.le,fun hne => ?_,?_⟩
  · unfold m
    split <;> first | exact le_rfl | exact hn e
  · rw [← he]
    exact sum_lt_sum hle ⟨g,ha,by simpa [m,receiver,hne] using h.residual hp⟩
  rw [trim_sum X H g h.init,crossing_identity,X.aggregate_cut_identity]
  have ht (i) : I.terminal i ∉ S ∩ C := by simp [h.dest i]
  have hs : I.source ∈ S ∩ C ↔ I.source ∈ S := by simp [h.src]
  have hm : ∑ e ∈ outCut tail head C, m e =
      (∑ e ∈ outCut tail head C, (if receiver tail head H g e ∈ S then X.aggregate e else 0)) -
      (if head H ∈ S then I.d2+I.d3 else 0) := by
    have eq (e) : m e = (if receiver tail head H g e ∈ S then X.aggregate e else 0) -
        (if e = H then (if head H ∈ S then I.d2 + I.d3 else 0) else 0) := by
      by_cases hh : e = H
      · subst e
        simp [m,rem,receiver]
        split <;> ring
      simp [m,rem,hh]
    simp only [eq,sum_sub_distrib,sum_ite_eq',if_pos hH]
  rw [if_neg (ht 0),if_neg (ht 1),if_neg (ht 2),h.tied,hm,if_congr hs rfl rfl]
  split_ifs <;> ring

omit [Fintype V] in
theorem Obstruction.forced (h : Obstruction X C H g)
    (R : DirectedPath tail head I.source (head g)) (hr : Supported (trim X C H g) R) :
    R.flow g = 1 := by
  obtain ⟨a,ha,hp⟩ := path_exit h.init h.src (mem_filter.mp h.crossing).2.2 R
  have he (e) (h1 : R.flow e = 1) : tail e ∈ C ∧ (head e ∈ C ∨ e = H ∨ e = g) := by
    by_contra h0
    have hh := hr e h1
    simp [trim,h0] at hh
  have ha' : head a = head g := by
    have hdiv := early_path h.init h.src (mem_filter.mp h.crossing).2.2 R ha hp (head g)
    have eq : early tail C R.flow = R.flow := by
      ext e
      rcases R.flow_eq_zero_or_one e with h0|h1
      · simp [early,h0]
      simp [early,(he e h1).1]
    rw [eq,R.div_flow] at hdiv
    by_contra hn
    simp [endpointBalance,Ne.symm hn] at hdiv
  rcases (he a hp).2 with hint|rfl|rfl
  · exact ((mem_filter.mp ha).2.2 hint).elim
  · exact (h.distinct ha'.symm).elim
  exact hp

theorem Obstruction.no_trim (h : Obstruction X C H g) :
    ¬ Blue tail head I.source (head H) (head g) (trim X C H g) I.d2 I.d3 := by
  rintro ⟨P,Q,R,hp,hq,hr,hb⟩
  have hs {t : V} (p : DirectedPath tail head I.source t)
      (hs : Supported (trim X C H g) p) : Supported (early tail C X.aggregate) p :=
    fun e he => (hs e he).trans_le (trim_le X C H g e).2.1
  refine h.noBlue ⟨P,Q,R,hs P hp,hs Q hq,hs R hr,fun e => ?_⟩
  specialize hb e
  by_cases hh : early tail C X.aggregate e = trim X C H g e
  · rwa [hh]
  have hm : tail e ∈ C ∧ head e ∉ C ∧ e ≠ H ∧ e ≠ g := by
    unfold trim early at hh
    split_ifs at hh <;> grind
  have hl := h.small_cross (show e ∈ outCut tail head C by simp [outCut,hm.1,hm.2.1])
    hm.2.2.1
  have hz : trim X C H g e = 0 := by simp [trim,hm.2.1,hm.2.2.1,hm.2.2.2]
  have z {t : V} {p : DirectedPath tail head I.source t}
      (hs : Supported (trim X C H g) p) : p.flow e = 0 :=
    (p.flow_eq_zero_or_one e).resolve_right (fun h1 => (hs e h1).ne hz.symm)
  simp [early,hm.1,z hp,z hq,z hr,abs_of_nonneg ((X.isFractional tail head).1 e),hl.le]

end Msverify.K3.Frontier
