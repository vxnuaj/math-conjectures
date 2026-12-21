/- Any failure has a covering path missing two distinct vertices. -/
import Msverify.K3.Independent.Bypass
import Msverify.K3.Independent.MiddleCharge

namespace Msverify.K3.Detour

open Finset Frontier Omit Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

theorem two_missed (he : I.d1 = I.d2) (ht : I.terminal 0 ≠ I.terminal 1)
    (bad : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P ∧
      ∃ u v, u ≠ v ∧ u ∉ I.source :: P.arcs.map head ∧ v ∉ I.source :: P.arcs.map head := by
  obtain ⟨P,hp⟩ := thread X he
  by_cases hv : I.terminal 0 ∈ I.source :: P.arcs.map head ∨
      I.terminal 1 ∈ I.source :: P.arcs.map head
  · obtain ⟨C,H,g,h⟩ := Frontier.necessary X he bad
    obtain ⟨Q,hq,hm⟩ := bypass h (all_high he hp hv)
    obtain ⟨i,_,hi⟩ := LatePair.omitted X he bad
    have hn : I.terminal i ≠ tail g := by
      intro heq
      exact h.dest i (heq.symm ▸ (mem_filter.mp h.crossing).2.1)
    exact ⟨Q,hq.cover,I.terminal i,tail g,hn,hi Q,hm⟩
  exact ⟨P,hp,I.terminal 0,I.terminal 1,ht,not_or.mp hv⟩

theorem necessary (X : K3FractionalFlow tail head I)
    (ht : I.terminal 0 ≠ I.terminal 1) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 3 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp,u,v,hne,hu,hv⟩ := two_missed (X := EqualTop.reduced X) rfl ht bad
  obtain ⟨h8,hc⟩ := MiddleCharge.length rfl hp bad
  let T := (I.source :: P.arcs.map head).toFinset
  have hn : v ∉ T := fun hm => hv (List.mem_toFinset.mp hm)
  have hn' : u ∉ insert v T := fun hm =>
    hu (List.mem_toFinset.mp ((mem_insert.mp hm).resolve_left hne))
  have hl := Finset.card_le_univ (insert u (insert v T))
  rw [card_insert_of_notMem hn',card_insert_of_notMem hn] at hl
  unfold T at hl
  rw [List.toFinset_card_of_nodup (show (I.source :: P.arcs.map head).Nodup from P.vertex_nodup),
    List.length_cons,List.length_map] at hl
  refine ⟨P,fun a ha => ?_,h8,hl,hc⟩
  have hh := hp.1 a ha
  rw [EqualTop.mass] at hh
  exact hh.trans_le (ForcedFull.mass_le X a)

open C1

/-- Necessary path in the original unsorted, unsplit question. -/
theorem long_path (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (bad : ¬ Good tail head s t d x) :
    ∃ σ : Equiv.Perm (Fin 3), Antitone (d ∘ σ) ∧
    ∃ P : DirectedPath tail head s (t (σ 2)),
      Supported x P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 3 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        d (σ 1) < m * (d (σ 1)-d (σ 2)) ∧ d (σ 1) < n * d (σ 2) := by
  have hf := (equationOne_iff ht hne).mp hx
  obtain ⟨σ,hs⟩ := exists_sort d
  let K : K3Instance tail head :=
    ⟨s,t ∘ σ,d ∘ σ,(ranked_iff_acyclic tail head).mpr hac,fun i => hne (σ i),
      fun i => hd (σ i),hs (by decide),hs (by decide)⟩
  have flow : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hf.1,fun w => ?_⟩
    rw [permute_balance,hf.2]
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp flow
  have h : Fails Y := by
    rintro ⟨r,hr⟩
    obtain ⟨p,hp⟩ := unpermute (d := d) σ r
    refine bad ⟨p,fun a => ?_⟩
    rw [hp,sorted_maximum hs,← hY]
    have hb : |routingLoad tail head (d ∘ σ) r a - Y.aggregate a| ≤ (d ∘ σ) 0 := hr a
    have := abs_le.mp hb
    constructor <;> linarith
  refine ⟨σ,hs,?_⟩
  rw [← hY]
  exact necessary Y (fun h => (show (0 : Fin 3) ≠ 1 by decide) (σ.injective (ht h))) h

theorem ten_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 10) : Good tail head s t d x := by
  by_contra bad
  obtain ⟨σ,_,P,_,h8,hl,_⟩ := long_path tail head s t d x hac ht hne hd hx bad
  omega

end Msverify.K3.Detour
