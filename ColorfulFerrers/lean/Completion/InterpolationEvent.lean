import Completion.Interpolation
import Completion.Selection

/-! Fitting with an arbitrary selection event, stated on the sampled product. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Stab.Interpolation
open Dist Leave
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] (w : ∀ i, Dist (V i))

theorem fit (hw : ∀ i a, 0 < (w i).p a) (P : Rel V)
    (D : Finset I) (hd : 2 ≤ D.card) (i : I) (hi : i ∈ D)
    (k : ℕ) (hk : 0 < k) (hg : grain w D k) (m : ℕ) (hm : 0 < m)
    (t : ℝ) (ht : 0 < t) (event : (Fin m → V i) → Prop)
    (half : 1 / 2 ≤ (draws (w i) m).mass event)
    (ok : ∀ u, event u → ∀ j, j ≠ i →
      incoherent w (profile i (empirical hm u) P) j ≤ t^2) :
    ∃ (u : Fin m → V i) (f : V i → (↥(univ.image u) → Prop) → Prop),
      event u ∧ (∀ a, Monotone (f a)) ∧
      distEdit w P (reconstruct i (univ.image u) f (restrict i (univ.image u) P)) ≤
        3 * ((D.card : ℝ) - 1) * t + 6 * k / (m * t^(D.card - 2)) := by
  obtain ⟨u,F,hu,hF,he⟩ := fit_event w hw P D hd i hi k hk hg m hm t ht event half ok
  obtain ⟨f,⟨hf,rfl⟩,_⟩ := (uses_iff i (univ.image u) F).mp hF
  exact ⟨u,f,hu,hf,he⟩

end Ferrers.Stab.Interpolation
