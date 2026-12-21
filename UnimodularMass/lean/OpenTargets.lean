import SparseEdit
import RankEntropy

noncomputable section
open Finset Real Matrix
open scoped Matrix

namespace Mass

/-- Precise remaining finite-box dimension question. This is a proposition,
not evidence for the assertion. -/
def DimensionTarget : Prop :=
  ∀ (r n : ℕ) (A : Mat r n) (l u : Vec n) (b : Vec r) (p : Vec n → ℝ),
    BoxIntegral A l u b → OnSet (Icc l u) p → meanOutput A (Icc l u) p b →
    balanceAt A (Icc l u) b p (dimLoss (centralDim A l u b))

theorem combineDimension (d : DimensionTarget)
    {n r : ℕ} {A : Mat r n} {l u : Vec n} {p : Vec n → ℝ} {b : Vec r}
    (tu : A.IsTotallyUnimodular) (hp : OnSet (Icc l u) p)
    (m : meanOutput A (Icc l u) p b) :
    balanceAt A (Icc l u) b p (min (rankCost A) (dimLoss (centralDim A l u b))) :=
  combineLosses (rankEntropy tu hp m) (d r n A l u b p (boxOfTU tu) hp m)

def marginMatrix (h m : ℕ) : Mat (h+m) (h*m) :=
  Matrix.of fun k i =>
    let x : Fin h × Fin m := finProdFinEquiv.symm i
    if k = Fin.castAdd m x.1 ∨ k = Fin.natAdd h x.2 then 1 else 0

def tableLoss (h m : ℕ) : ℝ :=
  let q : ℝ := 2^h
  (q-1)/2 * log (2*(m+q)) + log ((h:ℝ)*m+1) + 2*h*q^3*log (2*(h:ℝ)*m)

/-- Fixed finite boxes, including both entropy guarantees at height three.
Varying endpoints and countable limits are additional obligations. -/
def TableTarget : Prop :=
  ∀ (h m : ℕ), 0 < h → 0 < m →
    ∀ (l u : Vec (h*m)) (b : Vec (h+m)) (p : Vec (h*m) → ℝ),
      OnSet (Icc l u) p → meanOutput (marginMatrix h m) (Icc l u) p b →
      balanceAt (marginMatrix h m) (Icc l u) b p (tableLoss h m) ∧
      (h = 3 → balanceAt (marginMatrix h m) (Icc l u) b p (log (2*(m:ℝ))))
end Mass
