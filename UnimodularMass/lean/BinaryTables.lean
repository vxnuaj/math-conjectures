import BinaryCapacity
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
open Binary Stable Assignment
variable {h m : ℕ}

/-- The width-one comparison for positive cell weights, allowing different
input row and column margins and different input totals. -/
theorem binaryCount (hp : 0 < h) (mp : 0 < m) {b : Vec (h+m)}
    {w : Fin (h*m) → ℤ → ℝ} (hw : ∀ i, 0 < w i 0 ∧ 0 < w i 1)
    (Y : Finset (Vec (h+m))) (p : Vec (h+m) → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber (marginMatrix h m) (Icc 0 1) y).Nonempty) :
    0 < count (marginMatrix h m) 0 1 w b ∧
    exp (∑ y ∈ Y, log (count (marginMatrix h m) 0 1 w y) * p y) ≤
      (√(2*(m:ℝ)))^(h-1) * count (marginMatrix h m) 0 1 w b := by
  haveI : Nonempty (Fin h) := ⟨⟨0,hp⟩⟩
  have s := sites (h := h) (m := m) hw
  have a := (Counting.shifted (marginTU h m) s Y p pos norm mean ne).1
  have hb := (posCountIff s _).mp a
  refine ⟨a,?_⟩
  rw [identify w hb,show h-1 = Fintype.card (Fin h) - 1 by simp]
  apply Stable.coefficient (fixedDegree hb) (allStable hw hb) (fun x _ => wtPos hw x)
    (centralCap hw pos norm mean ne hb) (exp_pos _) mp
  intro x _ i
  simpa [d,counts] using sum_le_sum (s := univ) fun j _ => small (x j) i
end Mass.Tables
