import RowChange
import IntervalCounts
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.UnimodularRows
open Counting Discrete
variable {n r : ℕ} {A : Mat r n} {B : Mat r r} {I : Fin n → Set ℤ}
   {p : Vec n → ℝ} {b : Vec r} {U : Finset (Vec n)} {a : ℝ}

theorem changeMean (B : Mat r r) (m : meanOutput A U p b) :
    meanOutput (B*A) U p (B *ᵥ b) := by
  intro i
  simp only [← mulVec_mulVec]
  have eq (y : Vec r) : ((B *ᵥ y) i:ℝ) = ∑ j, (B i j:ℝ) * y j := by
    simp [mulVec,dotProduct]
  simp only [eq,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,m j]

theorem changeBalance (e : IsUnit B.det) (h : balanceAt (B*A) U (B *ᵥ b) p a) :
    balanceAt A U b p a := by
  have same : Hcond (B*A) U p = Hcond A U p := by
    rw [Dual.sumEnergy,Dual.sumEnergy]
    apply sum_congr rfl
    intro x _
    rw [← mulVec_mulVec]
    simp only [pushed,fiber,onIntegers e]
  obtain ⟨q,hq,off,c,t⟩ := h
  rw [same] at t
  exact ⟨q,hq,fun x n => off x (mt (onIntegers e _ _ _).mp n),c,t⟩

theorem uniform (h : UnimodularRows A) (I : Fin n → Set ℤ) (b : Vec r) :
    uniformBalance A I b (min (rankCost A) (dimLoss (intervalDim A I b))) := by
  obtain ⟨f,u⟩ := h.basis
  let B := (A.submatrix id f)⁻¹
  have e : IsUnit B.det := isUnit_nonsing_inv_det _ u
  have tu : (B*A).IsTotallyUnimodular := h.normalize u
  intro l u sub p hp hm
  apply changeBalance e
  have d : intervalDim (B*A) I (B *ᵥ b) = intervalDim A I b := by
    rw [intervalDim,realSet e,intervalDim]
  rw [rankCost,h.full,← d]
  exact combineLosses (rowEntropy tu hp (changeMean B hm))
    (uniformDim (fun _ _ _ => boxOfTU tu) _ _ sub p hp (changeMean B hm))

theorem integrable (h : UnimodularRows A) (box : ∀ i, (I i).OrdConnected)
    (hp : First p) (hs : inBox p I) (hm : liftA A *ᵥ avg p = liftV b) :
    balanced A I b p (min (rankCost A) (dimLoss (intervalDim A I b))) :=
  fromUniform (h.uniform I b) box hp hs hm

theorem weighted (h : UnimodularRows A) (box : ∀ i, (I i).OrdConnected)
    {w : Fin n → ℤ → ℝ} (s : ∀ i l u, Set.Icc l u ⊆ I i → Site (w i) l u)
    (p : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y) (norm : HasSum p 1)
    (b : Vec r) (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ne : ∀ y, 0 < p y → (points A I y).Nonempty ∧ Summable (Counting.term A I w y)) :
    ∃ Z : Vec r → ℝ, (∀ y, HasSum (Counting.term A I w y) (Z y)) ∧
      0 < Z b ∧ Summable (fun y => max (log (Z y) * p y) 0) ∧
      ∀ v, HasSum (fun y => log (Z y)*p y) v →
        exp v ≤ min ((2*√constant)^r) ((2:ℝ)^(intervalDim A I b-1)) * Z b := by
  simpa only [expCombined,h.full] using
    intervalOfBalance box s p pos norm b mean (h.uniform I b) ne

end Mass.UnimodularRows
