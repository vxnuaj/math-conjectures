/- A light guide missing two vertices in a common prefix and at least
one heavy destination beyond it. -/
import Msverify.K3.Independent.PrefixDetour
import Msverify.K3.Independent.SuffixBypass
import Msverify.K3.Independent.MiddleCharge

namespace Msverify.K3.ThreeMissed

open Finset Frontier Omit Depth Detour

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

theorem two_early (he : I.d1 = I.d2) (bad : Fails X) :
    ∃ C H g, Obstruction X C H g ∧
      ∃ p : DirectedPath tail head I.source (I.terminal 2),
        Covers X.aggregate (I.d2+I.d3) p ∧ p.flow H = 1 ∧
        tail g ∉ I.source :: p.arcs.map head ∧
        ∃ w ∈ C, w ≠ tail g ∧ w ∉ I.source :: p.arcs.map head := by
  obtain ⟨P,hp⟩ := thread X he
  obtain ⟨C,H,g,h,hh⟩ := eligible he bad hp
  have ha := ahead_of_cover h hp hh
  obtain ⟨q,hq,hk,hv⟩ := Ahead.bypass h ha
  have ha' : Ahead X C H q :=
    ⟨hq,hk H hh h.high.le,fun a hc hx => hk a (ha.2.2 a hc hx) hx⟩
  obtain ⟨p,hb,hl,hg,hw⟩ := Independent.Suffix.double_bypass_ahead h ha' hv
  exact ⟨C,H,g,h,p,⟨hb.1,fun r hr a hr' hx =>
    hl a (hk a (hp.2 r hr a hr' hx) hx) hx⟩,hb.2.1,hg,hw⟩

theorem three_missed (he : I.d1 = I.d2) (bad : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Covers X.aggregate (I.d2+I.d3) P ∧
      ∃ v w, w ≠ v ∧ v ∉ I.source :: P.arcs.map head ∧ w ∉ I.source :: P.arcs.map head ∧
        (∀ i, I.terminal i ≠ v ∧ I.terminal i ≠ w) ∧
        ∃ i, (i = 0 ∨ i = 1) ∧ I.terminal i ∉ I.source :: P.arcs.map head := by
  obtain ⟨C,H,g,h,p,hp,_,hg,w,hw,hne,hm⟩ := two_early he bad
  obtain ⟨i,hi,ht⟩ := LatePair.omitted X he bad
  refine ⟨p,hp,tail g,w,hne,hg,hm,fun j => ?_,i,hi,ht p⟩
  exact ⟨fun heq => h.dest j (heq.symm ▸ (mem_filter.mp h.crossing).2.1),
    fun heq => h.dest j (heq.symm ▸ hw)⟩

theorem necessary (X : K3FractionalFlow tail head I) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 4 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp,v,w,hne,hv,hw,ht,i,_,hi⟩ := three_missed (X := EqualTop.reduced X) rfl bad
  obtain ⟨h8,hc⟩ := MiddleCharge.length rfl hp bad
  let T := (I.source :: P.arcs.map head).toFinset
  have hn : v ∉ T := fun hm => hv (List.mem_toFinset.mp hm)
  have hn' : w ∉ insert v T := fun hm =>
    hw (List.mem_toFinset.mp ((mem_insert.mp hm).resolve_left hne))
  have hn'' : I.terminal i ∉ insert w (insert v T) := fun hm =>
    hi (List.mem_toFinset.mp ((mem_insert.mp ((mem_insert.mp hm).resolve_left
      (ht i).2)).resolve_left (ht i).1))
  have hl := Finset.card_le_univ (insert (I.terminal i) (insert w (insert v T)))
  rw [card_insert_of_notMem hn'',card_insert_of_notMem hn',card_insert_of_notMem hn] at hl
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
      Supported x P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 4 ≤ Fintype.card V ∧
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
  exact necessary Y h

theorem eleven_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 11) : Good tail head s t d x := by
  by_contra bad
  obtain ⟨σ,_,P,_,h8,hl,_⟩ := long_path tail head s t d x hac ht hne hd hx bad
  omega

end Msverify.K3.ThreeMissed
