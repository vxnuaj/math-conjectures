/- B17 instantiated with the two independently derived graph implications. -/
import Msverify.ExternalInputs.Planar.Graph
import Msverify.ExternalInputs.SeriesParallel.Routing
import Msverify.EstablishedBounds.LocationGraph

namespace Msverify.C1

theorem graph_exclusions {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq A] [DecidableEq V] {u v : A → V} {k : ℕ} [NeZero k]
    {s : V} {t : Fin k → V} {d : Fin k → ℝ} {x : A → ℝ}
    (ha : Acyclic u v) (hi : Function.Injective t) (ht : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : EquationOne u v s t d x)
    (hf : Fails u v s t d x) :
    ¬ Planar.Graph u v ∧ ¬ SeriesParallel.Graph u v :=
  exclusions hf (good_of_planar ha hi ht hd hx) (good_of_seriesParallel ha hi ht hd hx)

end Msverify.C1
