import Pivot.Local
import Pivot.Charges
import Pivot.Mixed
import Pivot.Decay
import Pivot.Pruning

open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (x : Dist X) (y : Dist Y) (z : Dist Z)
    (hx : ∀ a, 0 < x.p a) (hy : ∀ a, 0 < y.p a) (hz : ∀ a, 0 < z.p a)

include hx hy hz

/-- The expected mass of newly created ordered opponent pairs is at most
half the second moment of the initial opponent masses. -/
theorem gain_control (P : Arr X Y Z) (hg : Good P) :
    2 * gains (law x y z) P ≤ wedges (law x y z) P := by
  have h := gains_bound x y z P (new_pair hg)
  have a := mixed_bound x y z hx hy hz P hg
  have b := mixed_bound y z x hy hz hx _ hg.turn
  have c := mixed_bound z x y hz hx hy _ hg.turn.turn
  linarith only [h,a,b,c,wedge_bound x y z P hg]

theorem one_sided (P : Arr X Y Z) (hg : Good P) :
    ∃ Q, Good Q ∧ (∀ p q, ¬ Opp Q p q) ∧ (∀ p, Q p → P p) ∧
      cost (law x y z) P Q ^ 4 ≤ (64:ℝ)^4 * energy (law x y z) P := by
  have hw : ∀ p, 0 < (law x y z).p p :=
    fun p => mul_pos (hx p.1) (mul_pos (hy p.2.1) (hz p.2.2))
  exact primal_repair _ hw (fun _ h => cut_good h)
    (gain_control x y z hx hy hz) (prune x y z) P hg

end Ferrers.Stab.Pivot
