/- Classify strict rounding with a uniquely largest demand. -/
import Msverify.K3.Independent.StrictLead
import Msverify.K3.Independent.RankThree
import Msverify.K3.Independent.RankThreshold

namespace Msverify.K3.Lead

theorem classification (k : ℕ) [NeZero k] : UniqueStrict k ↔ k ≤ 3 :=
  (equivalence k).trans (LastEvent.classification k)

theorem three {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin 3 → V} {d : Fin 3 → ℝ} {x : A → ℝ}
    (ac : C1.Acyclic u v) (sep : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (i : Fin 3) (unique : ∀ j, j ≠ i → d j < d i) :
    ∃ r : Routing u v s t, (∀ j, Omit.Supported x (r j)) ∧
      ∀ a, |routingLoad u v d r a - x a| < d i :=
  strict LastEvent.three ac sep hd hx unique

end Msverify.K3.Lead
