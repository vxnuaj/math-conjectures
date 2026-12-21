import CountsDual
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {r n : ℕ} {A : Mat r n} {b : Vec r} {l u : Vec n} {a c : ℝ}
    {B : Finset (Vec n)} {p : Vec n → ℝ}

theorem balanceMono (h : balanceAt A B b p a) (le : a ≤ c) : balanceAt A B b p c := by
  obtain ⟨q,hq,hf,hs,he⟩ := h
  exact ⟨q,hq,hf,hs,le_trans (sub_le_sub_left le _) he⟩

theorem expDimLoss (d : ℕ) : exp (dimLoss d) = (2:ℝ)^(d-1) := by
  rw [dimLoss,exp_nat_mul,exp_log (by norm_num)]

theorem expCombined (A : Mat r n) (d : ℕ) :
    exp (min (rankCost A) (dimLoss d)) = min ((2*√constant)^(liftA A).rank) ((2:ℝ)^(d-1)) := by
  have cp : 0 < constant := by unfold constant; positivity
  rw [exp_monotone.map_min,expDimLoss,rankCost,exp_nat_mul,exp_log (by positivity)]

namespace Counting
open Info
variable {w : Fin n → ℤ → ℝ}

theorem weightedOfBalance (h : ∀ p, OnSet (Icc l u) p → meanOutput A (Icc l u) p b →
      balanceAt A (Icc l u) b p a)
    (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ exp (∑ y ∈ Y, log (count A l u w y) * p y) ≤
      exp a * count A l u w b := by
  let m (y) := if y ∈ Y then p y else 0
  have good (y) (hy : y ∈ Y) : m y = p y := if_pos hy
  have hm : OnSet Y m := by
    refine ⟨fun y => ?_,fun y hy => if_neg hy,(sum_congr rfl good).trans norm⟩
    unfold m; split
    next hy => exact (pos _ hy).le
    exact le_rfl
  have sub : Y ⊆ (Icc l u).image A.mulVec := by
    intro y hy
    obtain ⟨x,hx⟩ := ne _ hy
    exact mem_image.mpr ⟨x,mem_filter.mp hx⟩
  have bal (q) (hq : OnSet (Icc l u) q) (e : pushed A (Icc l u) q = m) :
      balanceAt A (Icc l u) b q a := by
    apply h q hq
    intro j
    rw [← mean j,← sum_congr rfl (f := fun y => m y * (y j:ℝ)) (fun y hy => by
      rw [good _ hy,mul_comm]),sumLaw (f := A.mulVec) hq hm e (fun y => (y j:ℝ))]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨c,g⟩ := (finiteDual hm sub).mp bal w s
  refine ⟨c,?_⟩
  rw [sum_congr rfl (g := fun y => m y * log (count A l u w y)) (fun y hy => by
    rw [good _ hy,mul_comm])]
  exact (exp_le_exp.mpr g).trans (by rw [add_comm,exp_add,exp_log c])

theorem weightedDimJensen (integral : BoxIntegral A l u b) (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ exp (∑ y ∈ Y, log (count A l u w y) * p y) ≤
      2^(centralDim A l u b - 1) * count A l u w b := by
  rw [← expDimLoss]
  exact weightedOfBalance (fun _ => dimensionEntropy integral) s Y p pos norm mean ne

theorem combinedJensen (tu : A.IsTotallyUnimodular) (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ exp (∑ y ∈ Y, log (count A l u w y) * p y) ≤
      min ((2*√constant)^(liftA A).rank) (2^(centralDim A l u b - 1)) * count A l u w b := by
  rw [← expCombined]
  exact weightedOfBalance (fun _ => combinedEntropy tu) s Y p pos norm mean ne

end Counting
end Mass
