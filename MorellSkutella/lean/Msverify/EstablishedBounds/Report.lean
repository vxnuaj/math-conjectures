/- Cost on a full chain and the scope of the old global-minimum proposal. -/
import Msverify.EstablishedBounds.Separation
import Msverify.EstablishedBounds.SpliceDAG
import Msverify.Counterexample.Threshold

namespace Msverify.EstablishedBounds.Report
open ExternalInputs

theorem chain_cost {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {n : ℕ} {t : Fin (n+1) → V} {d : Fin (n+1) → ℝ} {x : A → ℝ}
    (ha : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : PositiveDivisibilityChain d) (hx : C1.EquationOne u v s t d x) (c : A → ℝ) :
    ∃ p : Routing u v s t, (∀ a, |routingLoad u v d p a - x a| < C1.largest d) ∧
      cost c (routingLoad u v d p) ≤ cost c x := by
  obtain ⟨w,hw,hs⟩ := morellSkutella4_strict u v ((C1.ranked_iff_acyclic _ _).mpr ha) ht hd
    ((C1.equationOne_iff hi ht).mp hx)
  rw [C1.largest_eq_of_sorted (Chain.antitone hd)]
  let ok := fun p : Routing u v s t => ∀ a, |routingLoad u v d p a - x a| < d 0
  apply (route_hull_iff_cost (routingLoad u v d) ok x).mp _ c
  exact (route_hull_iff_weights _ _ _).mpr
    ⟨w.weight,w.nonneg,w.sum_weight,fun p h => hs p (lt_of_le_of_ne (w.nonneg p) (Ne.symm h)),hw⟩

theorem permuted_chain_cost {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {n : ℕ} {t : Fin (n+1) → V} {d : Fin (n+1) → ℝ} {x : A → ℝ}
    (ha : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (σ : Equiv.Perm (Fin (n+1))) (hd : PositiveDivisibilityChain (d ∘ σ))
    (hx : C1.EquationOne u v s t d x) (c : A → ℝ) :
    ∃ p : Routing u v s t, (∀ a, |routingLoad u v d p a - x a| < C1.largest d) ∧
      cost c (routingLoad u v d p) ≤ cost c x := by
  have hi' := hi.comp σ.injective
  have ht' : ∀ i, (t ∘ σ) i ≠ s := fun i => ht (σ i)
  have hf := (C1.equationOne_iff hi ht).mp hx
  have hw : C1.EquationOne u v s (t ∘ σ) (d ∘ σ) x :=
    (C1.equationOne_iff hi' ht').mpr ⟨hf.1,fun w => by rw [C1.permute_balance,hf.2]⟩
  obtain ⟨p,hp,hc⟩ := chain_cost ha hi' ht' hd hw c
  obtain ⟨q,hq⟩ := C1.unpermute (d := d) σ p
  rw [← funext hq] at hc hp
  rw [C1.largest_eq_of_sorted (Chain.antitone hd)] at hp
  rw [C1.sorted_maximum (Chain.antitone hd)]
  exact ⟨q,hp,hc⟩


open Splice

theorem failed_objectives {n : ℕ} [NeZero n] (h : 15 ≤ n) :
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq V) (_ : DecidableEq A)
      (u v : A → V) (s : V) (t : Fin n → V) (d : Fin n → ℝ) (x : A → ℝ),
      C1.Acyclic u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧ (∀ i, 0 < d i) ∧
      C1.EquationOne u v s t d x ∧
      ∀ f : Routing u v s t → ℝ,
        (∃ p, ∀ r, f p ≤ f r) ∧
        ¬ ∃ p, (∀ r, f p ≤ f r) ∧ ∀ a, |routingLoad u v d p a - x a| ≤ C1.largest d := by
  classical
  obtain ⟨V,A,fv,fa,ev,ea,u,v,s,t,d,x,hg,hi,ht,hd,hx,hbad⟩ :=
    C1.counterexampleAt_of_fifteen_le h
  obtain ⟨w,hw,_⟩ := mixture_of_fractional u v ((C1.ranked_iff_acyclic _ _).mpr hg) ht hd
    ((C1.equationOne_iff hi ht).mp hx)
  have nonempty (i) : Nonempty (DirectedPath u v s (t i)) := by
    by_contra! hn
    simpa using hw.2 i
  letI : Nonempty (Routing u v s t) := ⟨fun i => Classical.choice (nonempty i)⟩
  refine ⟨V,A,fv,fa,ev,ea,u,v,s,t,d,x,hg,hi,ht,hd,hx,fun f => ⟨?_,?_⟩⟩
  · obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨p,fun r => hp r (Finset.mem_univ r)⟩
  · rintro ⟨p,_,hp⟩
    obtain ⟨a,ha⟩ := hbad p
    have := abs_le.mp (hp a)
    rcases ha with h|h <;> linarith

end Msverify.EstablishedBounds.Report
