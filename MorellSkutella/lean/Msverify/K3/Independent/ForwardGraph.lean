/- The forward invariant gives an exact restriction on the open case. -/
import Msverify.K3.Independent.Forward
import Msverify.K3.Independent.History
import Msverify.K3.Live.EqualTop

namespace Msverify.K3.Forward

open Finset Packets

variable {V A Ω : Type*} [Fintype V] [Fintype A] [Fintype Ω] [DecidableEq V] [DecidableEq A]
  [DecidableEq Ω] {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

theorem ready_history {D b : ℝ} {p : Ω → ℝ} (hp : ∀ i, 0 < p i)
    (hb : 0 < b) (hle : b ≤ D) (sum : ∑ i, p i = 2*D+b)
    (L : List (Finset Ω)) (hs : ∀ E ∈ L, (∑ i ∈ E, p i) ≤ D ∨ D+b ≤ ∑ i ∈ E, p i) :
    Ready p D b (History p D b L) := by
  induction L with
  | nil => exact initial p D b History.free
  | cons E L ih =>
    apply (ih (fun e he => hs e (List.mem_cons_of_mem _ he))).step
      hp hb hle sum E (hs E (List.mem_cons_self ..))
    exact fun _ _ _ _ _ _ => History.step

theorem select (W : Data X Ω) (he : I.d1 = I.d2)
    {G : Ω → Ω → Ω → Prop} (h : Ready W.value I.d2 I.d3 G) :
    ∃ i ∈ W.target 0, ∃ j ∈ W.target 1, ∃ k ∈ W.target 2, G i j k := by
  have ht (i j : Fin 3) (hne : i ≠ j) :
      ∑ a ∈ W.target i ∪ W.target j, W.value a = I.demand i + I.demand j := by
    rw [sum_union (W.disjoint hne),W.target_sum,W.target_sum]
  have ha : W.target 0 ∪ W.target 1 ∪ W.target 2 = univ := by
    ext a
    simp only [mem_union,Data.target,mem_filter,mem_univ,true_and,iff_true]
    generalize W.label a = v
    fin_cases v <;> simp
  apply h.choose _ _ _ (W.nonempty 0) (W.nonempty 1) (W.nonempty 2)
  · rw [ht _ _ (by decide)]
    exact lt_add_of_pos_left _ I.d1_pos
  · rw [ht _ _ (by decide)]
    exact lt_add_of_pos_left _ I.d1_pos
  · rw [ht _ _ (by decide)]
    exact lt_add_of_pos_left _ I.d2_pos
  rw [ha,W.total he]
  linarith [I.d2_pos]

theorem outside (X : K3FractionalFlow tail head I) (he : I.d1 = I.d2)
    (hs : ∀ a, X.aggregate a ≤ I.d2 ∨ I.d2+I.d3 ≤ X.aggregate a) :
    ∃ r, FinalGood tail head X r := by
  classical
  obtain ⟨w,⟨W⟩⟩ := data X
  apply of_history W he (allow := fun x => x ≤ I.d2 ∨ I.d2+I.d3 ≤ x) hs
  exact fun L h => select W he (ready_history W.positive I.d3_pos I.d3_le_d2
    (W.total he) L h)

theorem reduced (X : K3FractionalFlow tail head I)
    (hs : ∀ a, ForcedFull.mass X a ≤ I.d2 ∨ I.d2+I.d3 ≤ ForcedFull.mass X a) :
    ∃ r, FinalGood tail head X r := by
  obtain ⟨r,hr⟩ := outside (EqualTop.reduced X) rfl (fun a => by
    rw [EqualTop.mass]
    exact hs a)
  exact ⟨r,EqualTop.transfer X r hr⟩

def Both : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (K : K3Instance u v) (Y : K3FractionalFlow u v K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    (∃ a, K.d2 + K.d3 < Y.aggregate a ∧ Y.aggregate a < 2*K.d2) →
    (∃ a, K.d2 < Y.aggregate a ∧ Y.aggregate a < K.d2 + K.d3) →
    ∃ r : Routing u v K.source K.terminal, FinalGood u v Y r

theorem exact_target : C1.ThreeDemands ↔ Both := by
  rw [EqualTop.iff_band]
  constructor
  · exact fun h V A _ _ _ _ u v K Y ht ho he hh _ => h V A u v K Y ht ho he hh
  intro h V A fv fa ev ea u v K Y ht ho he hh
  by_cases hb : ∃ a, K.d2 < Y.aggregate a ∧ Y.aggregate a < K.d2 + K.d3
  · exact h V A u v K Y ht ho he hh hb
  apply outside Y he
  intro a
  exact or_iff_not_imp_left.mpr fun hn => le_of_not_gt fun hlt => hb ⟨a,lt_of_not_ge hn,hlt⟩

end Msverify.K3.Forward
