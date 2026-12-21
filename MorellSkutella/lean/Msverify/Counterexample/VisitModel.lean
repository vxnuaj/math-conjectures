/- Local load tests with labelled visits. See VisitSplit.md. -/
import Msverify.Counterexample.EmptyVisit

namespace Msverify.VisitSplit
open EmptyVisit (Side)

/-- Original seven rows on one side. x and y are the long loads
on this and the opposite sides, z is this middle load and r this visit. -/
def Safe (p q : Side) (x y z r : ℝ) : Prop :=
  |x + z + r + (q.d - y) - p.start q| ≤ 1 ∧
  |(q.d - y) - (q.d - q.l)| ≤ 1 ∧
  |x + z + r - p.stem| ≤ 1 ∧
  |x + z - p.cross| ≤ 1 ∧
  |x - p.l| ≤ 1 ∧
  |z - p.f| ≤ 1 ∧
  |r - p.v| ≤ 1

def Fits (p q : Side) (M r s : ℝ) : Prop :=
  ∃ x y z : ℝ, (x = 0 ∨ x = p.d) ∧ (y = 0 ∨ y = q.d) ∧ (z = 0 ∨ z = M) ∧
    Safe p q x y z r ∧ Safe q p y x (M-z) s

/-- A copy receives the exact labels in S. Choose which visit each one
takes and realize the three private destinations. -/
def Local : Prop :=
  ∀ {m : ℕ} (p q : Side) (M : ℝ) (S : Finset (Fin m)) (w : Fin m → ℝ),
    p.f + q.f = M → M ≤ 1 → (∀ j, 0 < w j) → (∀ j, w j ≤ 1) →
    (let e := (∑ j ∈ S, w j) - (p.v + q.v);
     -(2/3 : ℝ) ≤ e ∧ e ≤ 1 ∧ (e ≤ 2/3 ∨ S.card ≤ 1)) →
    ∃ B : Fin m → Bool,
      Fits p q M (∑ j ∈ S, if B j then w j else 0) (∑ j ∈ S, if B j then 0 else w j)

end Msverify.VisitSplit
