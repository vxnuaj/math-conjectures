/- The later heavy destination cannot lie on a path to the light destination
   in a failing instance. -/
import Msverify.K3.Independent.FrontierSplice
import Msverify.K3.Independent.Flexible

namespace Msverify.K3.LatePair

open Q2.JointFractional Frontier Omit Finset

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {s u f t : V} {ρ : V → ℕ}

theorem data (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (hu : u = I.terminal 0 ∧ f = I.terminal 1 ∨ u = I.terminal 1 ∧ f = I.terminal 0) :
    Flexible.Data tail head I.source u f X.aggregate I.d2 I.d3 := by
  refine ⟨(X.isFractional tail head).1,I.d3_pos,I.d3_le_d2,fun S => ?_⟩
  let m := (if I.terminal 0 ∈ S then I.d2 else 0) +
    (if I.terminal 1 ∈ S then I.d2 else 0) + (if I.terminal 2 ∈ S then I.d3 else 0)
  have hp := I.d2_pos
  have hb := I.d3_pos
  have hd := I.d3_le_d2
  refine ⟨m,?_,?_,fun h => ?_,fun h => ?_,fun h h' => ?_,?_⟩
  · unfold m
    split_ifs <;> linarith
  · unfold m
    split_ifs <;> linarith
  · rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold m <;> rw [if_neg h] <;>
      split_ifs <;> linarith
  · rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold m <;> rw [if_neg h] <;>
      split_ifs <;> linarith
  · rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold m <;> rw [if_neg h,if_neg h'] <;>
      split_ifs <;> linarith
  rw [crossing_identity,X.aggregate_cut_identity,he]
  unfold m
  split_ifs <;> ring

/-- Extend a red prefix at u by a suffix past both heavy endpoints. -/
theorem extend (hg : IsRankedDAG tail head)
    (hr : ∀ e, ρ (tail e) < ρ (head e)) (hu : ρ f ≤ ρ u)
    (p : DirectedPath tail head s t) (hv : u ∈ p.arcs.map head)
    (P Q : DirectedPath tail head s u) (R : DirectedPath tail head s f)
    {x : A → ℝ} {D b : ℝ} (hn : ∀ e, 0 ≤ x e) (hb : 0 ≤ b) (hd : b ≤ D)
    (hbnd : ∀ e, |b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) - x e| ≤ D) :
    ∃ T : DirectedPath tail head s t,
      ∀ e, |D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) + b*(T.flow e : ℝ) - x e| ≤ D := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  have hp := (p.flow_eq_one_iff_mem a).mpr ha
  let C := univ.filter fun v => ρ v < ρ (head a)
  have hc (e) (he : head e ∈ C) : tail e ∈ C := by
    simp only [C,mem_filter,mem_univ,true_and] at he ⊢
    exact (hr e).trans he
  have hi : inCut tail head C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,hne,hm⟩ := mem_filter.mp he
    exact hne (hc e hm)
  have ho : a ∈ outCut tail head C := by simp [outCut,C,hr a]
  have hs : s ∈ C := by
    have he := crossing_identity tail head p.flow C
    simp_rw [p.div_flow] at he
    rw [sum_endpointBalance,hi,sum_empty] at he
    have := single_le_sum (f := p.flow) (fun e _ => p.flow_nonneg e) ho
    by_contra h
    rw [if_neg h] at he
    split at he <;> omega
  have ht : t ∉ C := by simpa [C,not_lt] using head_le hr p hp
  have use {w : V} (q : DirectedPath tail head s w) (hw : ρ w ≤ ρ (head a))
      (e : A) (he : q.flow e = 1) : tail e ∈ C :=
    mem_filter.mpr ⟨mem_univ _,(hr e).trans_le ((head_le hr q he).trans hw)⟩
  have hP : Supported (early tail C (fun _ => (1:ℝ))) P := by
    intro e h
    simp [early,use P le_rfl e h]
  obtain ⟨T,hT⟩ := splice hg hc hs ht p ho hp P hP
  refine ⟨T,fun e => ?_⟩
  specialize hbnd e
  rw [hT,abs_le]
  rw [abs_le] at hbnd
  by_cases h : tail e ∈ C
  · rw [if_pos h]
    constructor <;> linarith
  have h0 {w : V} (q : DirectedPath tail head s w) (hw : ρ w ≤ ρ (head a)) :
      q.flow e = 0 := (q.flow_eq_zero_or_one e).resolve_right
    fun h1 => h (use q hw e h1)
  rw [if_neg h]
  rw [h0 P le_rfl,h0 Q le_rfl,h0 R hu] at hbnd
  rw [h0 Q le_rfl,h0 R hu]
  rcases p.flow_eq_zero_or_one e with h1|h1 <;> rw [h1] <;>
    push_cast at hbnd ⊢ <;> constructor <;> linarith [hn e]


theorem solve (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (hr : ∀ e, ρ (tail e) < ρ (head e))
    (hu : u = I.terminal 0 ∧ f = I.terminal 1 ∨ u = I.terminal 1 ∧ f = I.terminal 0)
    (hl : ρ f ≤ ρ u) (p : DirectedPath tail head I.source (I.terminal 2))
    (hv : u ∈ p.arcs.map head) :
    ∃ q, FinalGood tail head X q := by
  have hne : u ≠ I.source ∧ f ≠ I.source := by
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨I.terminal_ne_source _,I.terminal_ne_source _⟩
  obtain ⟨P,Q,R,_,_,_,hb⟩ := (data X he hu).route I.dag hne.1 hne.2
  obtain ⟨T,hT⟩ := extend I.dag hr hl p hv P Q R (X.isFractional tail head).1
    I.d3_pos.le I.d3_le_d2 hb
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨triple (t := I.terminal) Q R T,fun a => ?_⟩
    rw [routingLoad,Fin.sum_univ_three]
    change |I.d1*(Q.flow a : ℝ) + I.d2*(R.flow a : ℝ) + I.d3*(T.flow a : ℝ) -
      X.aggregate a| ≤ I.d1
    rw [he]
    exact hT a
  refine ⟨triple (t := I.terminal) R Q T,fun a => ?_⟩
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1*(R.flow a : ℝ) + I.d2*(Q.flow a : ℝ) + I.d3*(T.flow a : ℝ) -
    X.aggregate a| ≤ I.d1
  rw [he,add_comm (I.d2 * (R.flow a : ℝ)) _]
  exact hT a

theorem omitted (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (h : ¬ ∃ q, FinalGood tail head X q) :
    ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧ ∀ p : DirectedPath tail head I.source (I.terminal 2),
      I.terminal i ∉ I.source :: p.arcs.map head := by
  obtain ⟨ρ,hr⟩ := I.dag
  rcases le_total (ρ (I.terminal 1)) (ρ (I.terminal 0)) with hl|hl
  · refine ⟨0,Or.inl rfl,fun p hp => ?_⟩
    have hv := (List.mem_cons.mp hp).resolve_left (I.terminal_ne_source 0)
    exact h (solve X he hr (Or.inl ⟨rfl,rfl⟩) hl p hv)
  refine ⟨1,Or.inr rfl,fun p hp => ?_⟩
  have hv := (List.mem_cons.mp hp).resolve_left (I.terminal_ne_source 1)
  exact h (solve X he hr (Or.inr ⟨rfl,rfl⟩) hl p hv)

end Msverify.K3.LatePair
