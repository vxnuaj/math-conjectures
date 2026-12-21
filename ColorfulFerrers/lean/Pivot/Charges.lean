import Pivot.Roles
import Pivot.Orient

/-! The six roles of an opponent pair are disjoint, including across the three cyclic
orders of the axes. Pairing the roles and averaging supplies the square of the degree. -/
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type}

theorem charge_arith (a b c d e f g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : a+b+c+d+e+f ≤ g) :
    4 * (a*b+c*d+e*f) ≤ g^2 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  have h1 : 0 ≤ (a+b)*(c+d) := by positivity
  have h2 : 0 ≤ (a+b+c+d)*(e+f) := by positivity
  nlinarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (e-f),h1,h2]

variable [Fintype X] [Fintype Y] [Fintype Z]
    (x : Dist X) (y : Dist Y) (z : Dist Z)

theorem degree_bound (P : Arr X Y Z) (hg : Good P) (p : Cell X Y Z) :
    let w := law x y z
    let v := law y z x
    let u := law z x y
    4 * (w.mass (Four P p) * w.mass (Five P p) +
      v.mass (Four (turn P) (spin p)) * v.mass (Five (turn P) (spin p)) +
      u.mass (Four (turn (turn P)) (spin (spin p))) *
        u.mass (Five (turn (turn P)) (spin (spin p)))) ≤ w.mass (Opp P p)^2 := by
  dsimp only
  refine charge_arith _ _ _ _ _ _ _ (mass_nn _ _) (mass_nn _ _) (mass_nn _ _)
    (mass_nn _ _) (mass_nn _ _) (mass_nn _ _) ?_
  rw [← mass_spin y z x, ← mass_spin y z x]
  rw [← mass_spin x y z, ← mass_spin x y z, ← mass_spin x y z, ← mass_spin x y z]
  unfold Dist.mass
  simp only [← Dist.add]
  exact (law x y z).mono (disjoint_roles hg p)

theorem wedge_bound (P : Arr X Y Z) (hg : Good P) :
    4 * (mixed (law x y z) P + mixed (law y z x) (turn P) +
      mixed (law z x y) (turn (turn P))) ≤ wedges (law x y z) P := by
  unfold mixed wedges
  rw [← avg_spin y z x, ← avg_spin x y z, ← avg_spin x y z]
  rw [← Dist.add, ← Dist.add, ← Dist.mul]
  exact (law x y z).mono (degree_bound x y z P hg)

end Ferrers.Stab.Pivot
