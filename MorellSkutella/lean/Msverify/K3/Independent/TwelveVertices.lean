/- Four omissions on the same long covering guide. -/
import Msverify.K3.Independent.JoinGuides
import Msverify.K3.Independent.SuffixCone

namespace Msverify.K3.TwelveVertices

open Finset Frontier Omit Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

theorem necessary (X : K3FractionalFlow tail head I) (ht : Function.Injective I.terminal) (h : Fails X) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 5 ≤ Fintype.card V ∧
      ∃ m n : ℕ, 2*(m+n) ≤ P.arcs.length+2 ∧
        I.d2 < m * (I.d2-I.d3) ∧ I.d2 < n * I.d3 := by
  have bad : Fails (EqualTop.reduced X) := by
    rintro ⟨p,hp⟩
    exact h ⟨p,EqualTop.transfer X p hp⟩
  obtain ⟨P,hp,hl⟩ := JoinGuides.four rfl bad ht (Independent.Suffix.Region.both_missed rfl bad)
  obtain ⟨h8,hc⟩ := MiddleCharge.length rfl hp bad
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
      Supported x P ∧ 8 ≤ P.arcs.length ∧ P.arcs.length + 5 ≤ Fintype.card V ∧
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
  exact necessary Y (ht.comp σ.injective) h

theorem twelve_vertices (tail head : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ)
    (hac : Acyclic tail head) (ht : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (small : Fintype.card V ≤ 12) : Good tail head s t d x := by
  by_contra bad
  obtain ⟨σ,_,P,_,h8,hl,_⟩ := long_path tail head s t d x hac ht hne hd hx bad
  omega

end Msverify.K3.TwelveVertices
