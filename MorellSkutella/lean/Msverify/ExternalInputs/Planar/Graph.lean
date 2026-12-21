/- E07. Combinatorial planar input, with one dart per end of each arc. -/
import Msverify.ExternalInputs.Planar.Euler.Plane
import Msverify.ExternalInputs.Planar.Embedding.Graph

namespace Msverify

variable {V A : Type*} [Fintype A] {u v : A → V}

def Planar.Graph (u v : A → V) :=
  ∃ o : A ⊕ A → ℕ, Planar.Euler.GenusZero (Sum.elim u v) o Sum.swap

theorem Planar.Graph.rotation [DecidableEq V] (G : Planar.Graph u v) :
    ∃ o, Planar.Rotation u v o := by
  obtain ⟨o, h⟩ := G
  exact ⟨o,h.distinct,h.plane⟩

namespace C1

variable [Fintype V] [DecidableEq A] [DecidableEq V] {k : ℕ} [NeZero k]
    {s : V} {t : Fin k → V} {d : Fin k → ℝ} {x : A → ℝ}

theorem good_of_planar (ha : Acyclic u v)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x)
    (G : Planar.Graph u v) : Good u v s t d x := by
  obtain ⟨o,R⟩ := G.rotation
  exact R.good ha hi ht hd hx

theorem fails_not_planar (ha : Acyclic u v)
    (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x)
    (hf : Fails u v s t d x) : ¬ Planar.Graph u v :=
  fun G => fails_iff.mp hf (good_of_planar ha hi ht hd hx G)

end C1
end Msverify
