/- The unrestricted cost-free weak three-demand assertion. -/
import Msverify.K3.Independent.RankDescent
import Msverify.K3.Independent.RankGeo

namespace Msverify.K3.LastEvent

theorem three : C1.ThreeDemands :=
  conditional fun _ _ _ hn hb hd => geometry hn hb hd

theorem supported {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : C1.Acyclic u v) (hn : ∀ i, t i ≠ s)
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow u v s t d x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧ ∀ a,
      |routingLoad u v d p a - x a| ≤ C1.largest d :=
  Game.weak_supported three ac hn hd hx

end Msverify.K3.LastEvent
