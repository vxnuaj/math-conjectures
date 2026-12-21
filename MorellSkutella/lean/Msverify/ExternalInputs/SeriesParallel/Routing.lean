/-
E08 as needed for B17. A direct proof of one strict routing for a
single-source aggregate flow, on the directed two-terminal graph class.
See SeriesParallel.md for citations and scope.
-/
import Msverify.ExternalInputs.SeriesParallel.Round
import Msverify.Shared.IntegralPathDecomposition

namespace Msverify.SeriesParallel

variable {V A I : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {t : I → V} {x : A → ℝ} {d : I → ℝ} {D : ℝ}

omit [DecidableEq A] in
theorem recover_source {z : V} {f : A → ℤ}
    (h : ∀ v, v ≠ s → div tail head f v = -(if z = v then 1 else 0)) :
    ∀ v, div tail head f v = endpointBalance s z 1 v := by
  have h' (v) (hv : v ≠ s) : div tail head f v = endpointBalance s z 1 v := by
    simp [h v hv, endpointBalance, hv, eq_comm]
  intro v
  by_cases hv : v = s
  · subst v
    have hz : (∑ v, endpointBalance s z 1 v) = 0 := by
      simp [endpointBalance, Finset.sum_sub_distrib]
    have hs : (∑ v, (div tail head f v - endpointBalance s z 1 v)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_div_eq_zero, hz, sub_zero]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)
      (fun v _ hvs => sub_eq_zero.mpr (h' v hvs))] at hs
    exact sub_eq_zero.mp hs
  · exact h' v hv

/-- Aggregate version allowing coincident non-source destinations. -/
theorem Graph.routing [Fintype I] [Nonempty I] [DecidableEq I]
    (B : Graph tail head) (dag : IsRankedDAG tail head)
    (ht : ∀ i, t i ≠ s) (hd : ∀ i, 0 < d i) (hub : ∀ i, d i ≤ D)
    (hx : FractionalMultiflow tail head s t d x) :
    ∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| < D := by
  obtain ⟨p,q,U,L⟩ := B
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hD := (hd i₀).trans_le (hub i₀)
  have b (v : V) (hv : v ≠ s) :
      net tail head Finset.univ x v = -mass d (atVertex t v) := by
    rw [net_all, hx.2, balance_away hv]
  obtain ⟨ha,hb⟩ := L.signs hx.1
  have hp (hne : p ≠ s) :
      net tail head Finset.univ x p = 0 ∧ atVertex t p = 0 := by
    have hc := b p hne
    have hm := mass_nonneg hd (atVertex t p)
    exact ⟨by linarith, mass_eq_zero hd (by linarith)⟩
  have hq : q ≠ s := by
    intro he
    have hpos : 0 < ∑ i, d i :=
      Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
    have hh : net tail head Finset.univ x q = ∑ i, d i := by
      rw [he, net_all, hx.2]
      simp [multiflowBalance, realEndpointBalance, fun i => (ht i).symm]
    linarith
  have hS : Fits d D (-net tail head Finset.univ x q) (atVertex t q) := by
    rw [b q hq,neg_neg]
    exact ⟨by simpa using hD, mass_eq_zero hd⟩
  obtain ⟨w⟩ := L.round hD hd hub hx.1 (s := s) (t := t)
    (fun v _ hv => b v hv)
    (fun hu => (hp (ne_of_mem_of_not_mem hu L.shape.2.1).symm).1)
    _ hS
  have bal (i : I) (v : V) (hv : v ≠ s) :
      div tail head (w.units i) v = -(if t i = v then 1 else 0) := by
    rw [← net_all, ← count_atVertex]
    by_cases hvp : v = p
    · subst v
      obtain ⟨hz,he⟩ := hp hv
      rw [w.entry,w.empty hz,he]
      simp
    by_cases hvq : v = q
    · subst v
      exact w.exit i
    by_cases hu : v ∈ U
    · exact w.inner v hu hv i
    · have hm : mass d (atVertex t v) = 0 := by
        have h := b v hv
        rw [L.off _ hvp hvq hu] at h
        linarith
      rw [L.off _ hvp hvq hu, mass_eq_zero hd hm]
      simp
  have unit (i : I) := exists_directedPath_eq_integerUnitFlow tail head
    (ht i) dag (w.units i) (fun a => (w.bounds a (Finset.mem_univ a)).1 i)
    (recover_source (bal i))
  choose r hr using unit
  refine ⟨r,fun a => ?_⟩
  unfold routingLoad
  simp_rw [← hr]
  exact (w.bounds a (Finset.mem_univ a)).2

end Msverify.SeriesParallel

namespace Msverify.C1

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {k : ℕ} [NeZero k] {t : Fin k → V}
  {x : A → ℝ} {d : Fin k → ℝ}

/-- Both strict bounds hold for the very same actual path tuple. -/
theorem strict_of_seriesParallel (hac : Acyclic tail head)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (B : SeriesParallel.Graph tail head) :
    ∃ r : Routing tail head s t, ∀ a,
      x a - largest d < routingLoad tail head d r a ∧
      routingLoad tail head d r a < x a + largest d := by
  obtain ⟨r,hr⟩ := B.routing ((ranked_iff_acyclic _ _).mpr hac) ht hd
    (D := largest d) (fun i => Finset.le_sup' d (Finset.mem_univ i))
    ((equationOne_iff hi ht).mp hx)
  refine ⟨r,fun a => ?_⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp (hr a)
  constructor <;> linarith

theorem good_of_seriesParallel (hac : Acyclic tail head)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (B : SeriesParallel.Graph tail head) :
    Good tail head s t d x := by
  obtain ⟨r,hr⟩ := strict_of_seriesParallel hac hi ht hd hx B
  exact ⟨r,fun a => ⟨(hr a).1.le,(hr a).2.le⟩⟩

theorem fails_not_seriesParallel (hac : Acyclic tail head)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (hf : Fails tail head s t d x) :
    ¬ SeriesParallel.Graph tail head :=
  fun B => fails_iff.mp hf (good_of_seriesParallel hac hi ht hd hx B)

end Msverify.C1
