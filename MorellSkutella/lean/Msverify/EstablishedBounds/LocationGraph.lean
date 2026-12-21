/- B17 under equation (1), including attainment. See Location.md. -/
import Msverify.EstablishedBounds.Aggregate
import Msverify.EstablishedBounds.Location
import Msverify.OneDemand

namespace Msverify.C1
open EstablishedBounds ExternalInputs

theorem at_least_three {n : ℕ} [NeZero n] (h : CounterexampleAt n) : 3 ≤ n := by
  by_contra! hf
  have hn := NeZero.ne n
  have : n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl
  · exact no_one_counterexample h
  · exact no_two_counterexample h

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {k : ℕ}

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem fails_permuted [NeZero k] {t : Fin k → V} {d : Fin k → ℝ} {x : A → ℝ}
    {σ : Equiv.Perm (Fin k)} (hs : Antitone (d ∘ σ)) (h : Fails tail head s t d x) :
    Fails tail head s (t ∘ σ) (d ∘ σ) x := by
  intro r
  obtain ⟨p,hp⟩ := unpermute (d := d) σ r
  obtain ⟨a,ha⟩ := h p
  rw [hp, sorted_maximum hs] at ha
  rw [largest_eq_of_sorted hs]
  exact ⟨a,ha⟩

theorem fails_tail {t : Fin (k+2) → V} {d : Fin (k+2) → ℝ} {x : A → ℝ}
    (hac : Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (hf : Fails tail head s t d x)
    (σ : Equiv.Perm (Fin (k+2))) (hs : Antitone (d ∘ σ)) :
    ¬ PositiveDivisibilityChain (fun i : Fin (k+1) => d (σ i.succ)) := by
  intro hc
  have h := (equationOne_iff hi ht).mp hx
  have H : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨h.1,fun v => ?_⟩
    rw [permute_balance,h.2]
  obtain ⟨r,hr⟩ := chainTail tail head ((ranked_iff_acyclic _ _).mpr hac)
    (fun i => ht (σ i)) (fun i => hd (σ i)) hs H hc
  obtain ⟨a,ha⟩ := fails_permuted hs hf r
  rw [largest_eq_of_sorted hs] at ha
  simp only [Function.comp_def] at ha
  rcases ha with h'|h' <;> linarith [abs_le.mp (hr a)]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem exclusions [NeZero k] {t : Fin k → V} {d : Fin k → ℝ} {x : A → ℝ}
    (hf : Fails tail head s t d x) {P S : Prop}
    (hP : P → Good tail head s t d x) (hS : S → Good tail head s t d x) :
    ¬ P ∧ ¬ S :=
  ⟨fun hp => fails_iff.mp hf (hP hp), fun hs => fails_iff.mp hf (hS hs)⟩

/-- The minimum over all actual routings, specified by attainment and a
matching lower bound. No extra nonemptiness hypotheses are required. -/
theorem optimal_excess {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (hac : Acyclic tail head) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne tail head s t d x)
    (hf : Fails tail head s t d x)
    (σ : Equiv.Perm (Fin 3)) (hs : Antitone (d ∘ σ)) :
    ¬ RealDivides (d (σ 2)) (d (σ 1)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ d (σ 2) / 3 ∧
      (∃ r : Routing tail head s t, ∀ a, |routingLoad tail head d r a - x a| ≤ largest d + ε) ∧
      ∀ r : Routing tail head s t, ∃ a, largest d + ε ≤ |routingLoad tail head d r a - x a| := by
  classical
  have h := (equationOne_iff hi ht).mp hx
  have H : FractionalMultiflow tail head s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨h.1,fun v => ?_⟩
    rw [permute_balance,h.2]
  have hg := (ranked_iff_acyclic _ _).mpr hac
  refine ⟨three_necessary tail head hg (fun i => ht (σ i)) (fun i => hd (σ i))
    hs H (fails_permuted hs hf),?_⟩
  obtain ⟨r,hr⟩ := three_third tail head hg (fun i => ht (σ i)) (fun i => hd (σ i)) hs H
  obtain ⟨p,hp⟩ := unpermute (d := d) σ r
  obtain ⟨a,_⟩ := hf p
  letI : Nonempty A := ⟨a⟩
  let err (q : Routing tail head s t) (b : A) := |routingLoad tail head d q b - x b|
  let m (q) := Finset.univ.sup' Finset.univ_nonempty (err q)
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image Finset.univ m ⟨p,Finset.mem_univ p⟩
  refine ⟨m q - largest d,?_,?_,?_,?_⟩
  · obtain ⟨b,hb⟩ := hf q
    have he : largest d < err q b := by
      unfold err
      rw [lt_abs]
      rcases hb with hb|hb
      · right; linarith
      · left; linarith
    exact sub_pos.mpr (he.trans_le (Finset.le_sup' (err q) (Finset.mem_univ b)))
  · apply sub_le_iff_le_add.mpr
    apply (hq p (Finset.mem_univ p)).trans
    apply Finset.sup'_le
    intro b _
    unfold err
    rw [hp,sorted_maximum hs,add_comm]
    exact hr b
  · rw [add_sub_cancel]
    exact ⟨q,fun b => Finset.le_sup' (err q) (Finset.mem_univ b)⟩
  · intro u
    obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (err u)
    rw [add_sub_cancel]
    exact ⟨b,(hq u (Finset.mem_univ u)).trans_eq hb⟩

end Msverify.C1
