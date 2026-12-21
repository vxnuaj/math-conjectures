/- Count the early middle arcs separately from both cut charges. -/
import Msverify.K3.Independent.MiddleCharge
import Msverify.K3.Independent.SuffixLate
import Msverify.K3.Independent.ForwardOrder

namespace Msverify.K3.OrderedLength

open Finset Omit Depth Independent.Suffix Frontier MiddleCharge

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {H M : A} {C : Finset V}
  {P : DirectedPath tail head I.source (I.terminal 2)}

noncomputable def extra (X : K3FractionalFlow tail head I)
    (P : DirectedPath tail head I.source (I.terminal 2)) (C : Finset V) :=
  (spare X P).filter fun a => tail a ∈ C

theorem adjusted (h : Split X C H) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (hh : P.flow H = 1) (bad : Fails X) :
    8 + (extra X P C).card ≤ P.arcs.length ∧
    ∃ m n : ℕ, 2*(m+n) + (extra X P C).card ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  obtain ⟨m,hm,hc⟩ := active_bound h.tied hp bad
  obtain ⟨n,hn,hs⟩ := Independent.Suffix.Late.spare_bound h hh hp.1 bad
  have hl := lengths I.d3_pos I.d3_le_d2 hm hn
  have hc' : (active X P).card + (spare X P).card = P.arcs.length := by
    rw [active,spare,card_sdiff_add_card_eq_card (filter_subset _ _),
      List.toFinset_card_of_nodup P.arc_nodup]
  have eq : (extra X P C).card + (Late.lateSpare X P C).card = (spare X P).card :=
    card_filter_add_card_filter_not ..
  exact ⟨by omega,m,n,by omega,hm,hn⟩

theorem ordered (he : I.d1 = I.d2) (bad : Fails X) :
    ∃ (P : DirectedPath tail head I.source (I.terminal 2)) (M H : A),
      Covers X.aggregate (I.d2+I.d3) P ∧
      I.d2 < X.aggregate M ∧ X.aggregate M < I.d2+I.d3 ∧
      I.d2+I.d3 < X.aggregate H ∧ X.aggregate H < 2*I.d2 ∧
      P.flow M = 1 ∧ P.flow H = 1 ∧ Q2.Endpoint.Before tail head P.flow M H ∧
      9 ≤ P.arcs.length ∧ ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+1 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  obtain ⟨P,hp⟩ := thread X he
  obtain ⟨C,H,g,h,ph,hu⟩ := ForwardOrder.band_obstruction he bad hp
  obtain ⟨M,mc,ml,mh⟩ := ForwardOrder.middle h
  obtain ⟨q,hq,qm,qh,hb⟩ := ForwardOrder.guide h hp ph mc ml mh
  have hm : M ∈ extra X q C := mem_filter.mpr ⟨mem_filter.mpr
    ⟨List.mem_toFinset.mpr ((q.flow_eq_one_iff_mem M).mp qm),
      fun v => ml.not_ge v.2.le,fun v => mh.not_ge v.1.le⟩,h.init M mc⟩
  have hc := card_pos.mpr (show (extra X q C).Nonempty from ⟨M,hm⟩)
  obtain ⟨hl,m,n,hs,hm',hn⟩ := adjusted h.toSplit hq qh bad
  exact ⟨q,M,H,hq,ml,mh,h.high,hu,qm,qh,hb,by omega,m,n,by omega,hm',hn⟩

theorem necessary (X : K3FractionalFlow tail head I) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 9 ≤ P.arcs.length ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+1 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,_,_,hp,_,_,_,_,_,_,_,h9,hc⟩ := ordered rfl bad
  refine ⟨P,fun a ha => ?_,h9,hc⟩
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
      Supported x P ∧ 9 ≤ P.arcs.length ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+1 ∧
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


/-- A bound on the span of ranks to one light terminal suffices if the
demand order is given. The aggregate support need not fill the DAG. -/
theorem bounded_height (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : Antitone d) (hx : EquationOne tail head s t d x)
    (ρ : V → ℕ) (hr : ∀ a, ρ (tail a) < ρ (head a))
    (bound : ρ (t 2) ≤ ρ s + 8) : Good tail head s t d x := by
  let K : K3Instance tail head :=
    ⟨s,t,d,⟨ρ,hr⟩,hne,hd,hs (by decide),hs (by decide)⟩
  obtain ⟨Y,hY⟩ := (K.fractional_iff_exists_aggregate tail head x).mp
    ((equationOne_iff ht hne).mp hx)
  by_contra h
  have bad : Fails Y := by
    rintro ⟨r,hr'⟩
    refine h ⟨r,fun a => ?_⟩
    rw [largest_eq_of_sorted hs,← hY]
    have hh : |routingLoad tail head d r a - Y.aggregate a| ≤ d 0 := hr' a
    exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  obtain ⟨P,_,h9,_⟩ := necessary Y bad
  have sub : Set.MapsTo (fun a => ρ (tail a)) P.arcs.toFinset (Ico (ρ s) (ρ (t 2))) := by
    intro a ha
    have hm := (P.flow_eq_one_iff_mem a).mpr (List.mem_toFinset.mp ha)
    exact mem_Ico.mpr ⟨Detour.start hr P hm,(hr a).trans_le (Frontier.head_le hr P hm)⟩
  have inj : Set.InjOn (fun a => ρ (tail a)) P.arcs.toFinset := by
    intro a ha e he hh
    by_contra ne
    have ho := Detour.arranged hr P ((P.flow_eq_one_iff_mem a).mpr (List.mem_toFinset.mp ha))
      ((P.flow_eq_one_iff_mem e).mpr (List.mem_toFinset.mp he)) ne
    change ρ (tail a) = ρ (tail e) at hh
    have := hr a
    have := hr e
    omega
  have hc := card_le_card_of_injOn _ sub inj
  rw [List.toFinset_card_of_nodup P.arc_nodup,Nat.card_Ico] at hc
  omega

end Msverify.K3.OrderedLength
