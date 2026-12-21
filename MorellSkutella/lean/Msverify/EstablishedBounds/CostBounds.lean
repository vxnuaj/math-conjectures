/- Fixed-demand applications of the transfer theorem. -/
import Msverify.ExternalInputs.CostTransfer
import Msverify.EstablishedBounds.Minimum
import Msverify.K3.Live.AbsorbedBranch

namespace Msverify.CostTransfer
open EstablishedBounds

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {s : V} {tail head : A → V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}

/-- The reduced hypotheses of the transfer theorem hold unconditionally
for every positive multiplier on sorted triples. -/
theorem radius (hd : ∀ i, 0 < d i) (hs : Antitone d) {j : ℕ} (hj : 1 ≤ j) :
    Rounds d (d 0 + excess (d 1) (d 2) j) := by
  intro V A fv fa ev ea u v s b y hg hi ht hy
  obtain ⟨P,hP⟩ := three_multiplier u v ((C1.ranked_iff_acyclic _ _).mpr hg) ht hd hs
    ((C1.equationOne_iff hi ht).mp hy) j hj
  refine ⟨P,fun a => ?_⟩
  have ha := abs_le.mp (hP a)
  unfold excess
  constructor <;> linarith

theorem radius_nonnegative (hd : ∀ i, 0 < d i) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ d 0 + excess (d 1) (d 2) j := by
  apply add_nonneg (hd 0).le
  rcases le_total ((j:ℝ)*d 2) (d 1) with h|h
  · rw [excess_left hj h]
    exact sub_nonneg.mpr h
  rw [excess_right hj h]
  apply sub_nonneg.mpr
  have hp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  exact (div_le_iff₀ hp).mpr (by rwa [mul_comm])

theorem three_mixture
    (hg : C1.Acyclic tail head) (hi : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : Antitone d) (hx : C1.EquationOne tail head s t d x) :
    ∃ j : ℕ, 1 ≤ j ∧
      (∀ i : ℕ, 1 ≤ i → excess (d 1) (d 2) j ≤ excess (d 1) (d 2) i) ∧
      excess (d 1) (d 2) j ≤ d 2 / 3 ∧
      let D := d 0 + excess (d 1) (d 2) j
      let y := fun p : Routing tail head s t => routingLoad tail head d p
      x ∈ convexHull ℝ (y '' {p | ∀ a, x a - 2*D ≤ y p a ∧ y p a ≤ x a + 2*D}) := by
  obtain ⟨j,_,hj,hmin,hl,hu⟩ :=
    best_excess (d 1) (d 2) (hd 2) (hs (by decide : (1 : Fin 3) ≤ 2))
  exact ⟨j,hj,hmin,hl.trans hu,hull (radius hd hs hj) (radius_nonnegative hd hj) hg hi hne hx⟩

theorem absorbed_mixture
    (hg : C1.Acyclic tail head) (hi : Function.Injective t) (hne : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hs : Antitone d) (hx : C1.EquationOne tail head s t d x)
    (h2 : d 1 < 2*d 2) (h1 : 2*d 2 ≤ d 0) :
    let y := fun p : Routing tail head s t => routingLoad tail head d p
    x ∈ convexHull ℝ (y '' {p | ∀ a, x a - 2*d 0 ≤ y p a ∧ y p a ≤ x a + 2*d 0}) := by
  have hr : Rounds d (C1.largest d) := by
    intro W B fw fb ew eb u v r b y ha hh ht hy
    exact K3.Live.equationOne_absorbed ha hh ht hd hy (Equiv.refl _) hs h2 h1
  rw [C1.largest_eq_of_sorted hs] at hr
  exact hull hr (hd 0).le hg hi hne hx

end Msverify.CostTransfer
