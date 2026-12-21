import ThreeRows
import Integrable
import IntervalCounts
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Counting Discrete

theorem threeCount (mp : 0 < m) {l u : Vec (3*m)} {b : Vec (3+m)}
    {w : Fin (3*m) → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec (3+m))) (p : Vec (3+m) → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber (marginMatrix 3 m) (Icc l u) y).Nonempty) :
    0 < count (marginMatrix 3 m) l u w b ∧
    exp (∑ y ∈ Y, log (count (marginMatrix 3 m) l u w y) * p y) ≤
      2*(m:ℝ) * count (marginMatrix 3 m) l u w b := by
  simpa only [exp_log (by positivity : 0 < 2*(m:ℝ))] using
    weightedOfBalance (fun _ => threeBalance mp) s Y p pos norm mean ne

variable {I : Fin (3*m) → Set ℤ}

theorem threeIntegrable (mp : 0 < m) (box : ∀ i, (I i).OrdConnected)
    {p : Vec (3*m) → ℝ} {b : Vec (3+m)} (hp : First p) (hs : inBox p I)
    (hm : liftA (marginMatrix 3 m) *ᵥ avg p = liftV b) :
    balanced (marginMatrix 3 m) I b p (log (2*(m:ℝ))) :=
  fromUniform (fun _ _ _ _ => threeBalance mp) box hp hs hm

theorem threeSeries (mp : 0 < m) (box : ∀ i, (I i).OrdConnected)
    {w : Fin (3*m) → ℤ → ℝ}
    (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec (3+m) → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec (3+m)) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points (marginMatrix 3 m) I y).Nonempty ∧
      Summable (Counting.term (marginMatrix 3 m) I w y)) :
    ∃ Z : Vec (3+m) → ℝ, (∀ y, HasSum (Counting.term (marginMatrix 3 m) I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v → exp v ≤ 2*(m:ℝ) * Z b := by
  simpa only [exp_log (by positivity : 0 < 2*(m:ℝ))] using
    intervalOfBalance box s p pos norm b mean (fun _ _ _ _ => threeBalance mp) ne
end Mass.Tables
