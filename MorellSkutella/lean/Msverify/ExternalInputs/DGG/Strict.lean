/- Existence part of Dinitz–Garg–Goemans 3.5 on the DAG inputs of C1. -/
import Msverify.ExternalInputs.DGG.Perturb
import Msverify.Shared.IntegralPathDecomposition
import Msverify.Question

namespace Msverify.DGG
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {U : V → Prop}
variable {I : Type*} [Fintype I] [DecidableEq I] {s : V} {t : I → V} {d : I → ℝ} {D : ℝ}
  {ρ : V → ℕ}

theorem round_state (hr : ∀ e, ρ (u e) < ρ (v e)) (hd : ∀ i, 0 < d i)
    (hD : 0 < D) (hd' : ∀ i, d i ≤ D) (h : Valid u v s t d f U) :
    Rounded u v s t d D f U := by
  induction hn : size ρ t f using Nat.strong_induction_on generalizing t f U with
  | h n ih =>
    have smaller : ∀ t' f' U', size ρ t' f' < n → Valid u v s t' d f' U' →
        Rounded u v s t' d D f' U' := fun _ _ _ lt hv => ih _ lt hv rfl
    by_cases done : ∀ i, t i = s
    · refine ⟨fun _ _ => 0,by simp,?_,by simp [Load],?_,?_⟩
      · simp [div,endpointBalance,done]
      · intro a
        simpa [Load] using add_pos_of_nonneg_of_pos (h.flow.1 a) hD
      · simpa [Load] using (show ∀ a, U (v a) → (0:ℝ) ≤ D from fun _ _ => hD.le)
    by_cases no : Stuck v t d f U
    · push Not at done
      obtain ⟨i,hi⟩ := done
      have ne := nonempty hd h i hi
      obtain ⟨h',sub,no'⟩ := protect h no
      obtain ⟨g,hg,hb,ha⟩ := alternating ne (continuation hr hd h' no')
      obtain ⟨δ,hs⟩ := step_exists hg (has_forward hr hg hb ha) t d
      apply return_edit sub hg hs
      have hv := edit_valid h' hg hb no' hs
      rcases progress hg hs ρ with lt|⟨le,j,a,hm⟩
      · exact smaller _ _ _ (lt.trans_eq hn) hv
      exact slide_step hr hd hd' smaller (le.trans_eq hn) hv hm
    unfold Stuck at no
    push Not at no
    obtain ⟨i,a,hm⟩ := no
    exact slide_step hr hd hd' smaller hn.le h hm

omit [DecidableEq I] in
theorem strict (hg : IsRankedDAG u v) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hD : 0 < D) (hd' : ∀ i, d i ≤ D)
    (hf : FractionalMultiflow u v s t d f) :
    ∃ P : Routing u v s t, ∀ a, routingLoad u v d P a < f a + D ∧
      (f a = 0 → routingLoad u v d P a = 0) := by
  classical
  obtain ⟨ρ,hr⟩ := hg
  have h : Valid u v s t d f (fun _ => False) :=
    ⟨hf,by simp,by simp,by simp,by simp⟩
  obtain ⟨g,hn,hb,hz,hl,_⟩ := round_state hr hd hD hd' h
  choose P hp using fun i =>
    exists_directedPath_eq_integerUnitFlow u v (ht i) ⟨ρ,hr⟩ (g i) (hn i) (hb i)
  refine ⟨P,fun a => ?_⟩
  have he : routingLoad u v d P a = Load d g a := by simp only [routingLoad,Load,hp]
  rw [he]
  exact ⟨hl a,hz a⟩

theorem e04 {n : ℕ} [NeZero n] {t : Fin n → V} {d : Fin n → ℝ}
    (hg : C1.Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : C1.EquationOne u v s t d f) :
    ∃ P : Routing u v s t, ∀ a, routingLoad u v d P a < f a + C1.largest d ∧
      (f a = 0 → routingLoad u v d P a = 0) :=
  strict ((C1.ranked_iff_acyclic _ _).mpr hg) ht hd
    ((hd 0).trans_le (Finset.le_sup' d (Finset.mem_univ 0)))
    (fun i => Finset.le_sup' d (Finset.mem_univ i)) ((C1.equationOne_iff hi ht).mp hx)

end Msverify.DGG
