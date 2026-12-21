import TreeTables
import VariableTables
import Integrable
import IntervalCounts
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Counting Discrete
theorem treeCount {l u : Vec (h*m)} {b : Vec (h+m)}
    {w : Fin (h*m) → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec (h+m))) (p : Vec (h+m) → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber (marginMatrix h m) (Icc l u) y).Nonempty) :
    0 < count (marginMatrix h m) l u w b ∧
    exp (∑ y ∈ Y, log (count (marginMatrix h m) l u w y) * p y) ≤
      treeFactor h m * count (marginMatrix h m) l u w b := by
  simpa only [treeExp h m] using
    weightedOfBalance (fun _ => treeBalance) s Y p pos norm mean ne

variable {I : Fin (h*m) → Set ℤ}

theorem treeIntegrable (box : ∀ i, (I i).OrdConnected)
    {p : Vec (h*m) → ℝ} {b : Vec (h+m)} (hp : First p) (hs : inBox p I)
    (hm : liftA (marginMatrix h m) *ᵥ avg p = liftV b) :
    balanced (marginMatrix h m) I b p (treeLoss h m) :=
  fromUniform (fun _ _ _ _ => treeBalance) box hp hs hm

theorem treeSeries (box : ∀ i, (I i).OrdConnected)
    {w : Fin (h*m) → ℤ → ℝ}
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec (h+m) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec (h+m)) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points (marginMatrix h m) I y).Nonempty ∧
      Summable (Counting.term (marginMatrix h m) I w y)) :
    ∃ Z : Vec (h+m) → ℝ, (∀ y, HasSum (Counting.term (marginMatrix h m) I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v → exp v ≤ treeFactor h m * Z b := by
  simpa only [treeExp h m] using
    intervalOfBalance box s p pos norm b mean (fun _ _ _ _ => treeBalance) ne

end Mass.Tables
