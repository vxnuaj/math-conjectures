import Msverify.K3.Independent.EightCertificate
import Msverify.K3.Independent.EightClosure
import Msverify.K3.Independent.EightGraph

namespace Msverify.K3.Eight

open Omit

theorem wins : Wins :=
  wins_of_stable Check.stable Check.has_root Check.root_goal

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

/-- No restriction on graph size, the number of levels, or the largest
demand beyond the ordering in K3Instance. -/
theorem strict (X : K3FractionalFlow tail head I) (ratio : 2*I.d2 = 3*I.d3) :
    ∃ r : Routing tail head I.source I.terminal,
      (∀ i, Supported X.aggregate (r i)) ∧
      ∀ a, |routingLoad tail head I.demand r a - X.aggregate a| < I.d1 :=
  larger wins X ratio

theorem good (X : K3FractionalFlow tail head I) (ratio : 2*I.d2 = 3*I.d3) :
    ∃ r, FinalGood tail head X r := ratio_good wins X ratio

end Msverify.K3.Eight
