import TripleGeometry
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Worst
open Info
variable {n r k d : ℕ} {A : Mat r n} {b : Vec r} {l u : Vec n}
    {Y : Finset (Vec r)} {p : Vec r → ℝ}

def admissible (k d : ℕ) (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  A.IsTotallyUnimodular ∧ Icc l u ⊆ Icc (0 : Vec n) 1 ∧
    (liftA A).rank ≤ k ∧ centralDim A l u b ≤ d

def logN (A : Mat r n) (l u : Vec n) (y : Vec r) :=
  log ((fiber A (Icc l u) y).card : ℝ)

def countLosses (k d : ℕ) : Set ℝ :=
  {t | ∃ (r n : ℕ) (A : Mat r n) (l u : Vec n) (b : Vec r) (Y : Finset (Vec r))
      (p : Vec r → ℝ), admissible k d A l u b ∧ OnSet Y p ∧ Y ⊆ (Icc l u).image A.mulVec ∧
      (∀ j, ∑ y ∈ Y, p y * (y j:ℝ) = (b j:ℝ)) ∧
      t = (∑ y ∈ Y, p y * logN A l u y) - logN A l u b}

/-- If order is False the only constraint on the output is support on the
target fiber. If True, all scalar convex comparisons must also hold. -/
def entropyLosses (order : Prop) (k d : ℕ) : Set ℝ :=
  {t | ∃ (r n : ℕ) (A : Mat r n) (l u : Vec n) (b : Vec r) (p : Vec n → ℝ),
      admissible k d A l u b ∧ OnSet (Icc l u) p ∧ meanOutput A (Icc l u) p b ∧
      ∀ q, OnSet (Icc l u) q → (∀ x, A *ᵥ x ≠ b → q x = 0) →
        (order → boxOrder (Icc l u) p q) → t ≤ Hcond A (Icc l u) p - Hfin (Icc l u) q}

theorem embed (order : Prop) (k d : ℕ) : countLosses k d ⊆ entropyLosses order k d := by
  rintro t ⟨r,n,A,l,u,b,Y,p,c,hp,sub,mean,rfl⟩
  obtain ⟨w,hw,eq,e⟩ := condGibbs (W := fun _ => 1) hp sub (fun _ _ => zero_lt_one)
  have m : meanOutput A (Icc l u) w b := by
    intro i
    rw [← mean i,sumLaw hw hp eq (fun y => (y i:ℝ))]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h : Hcond A (Icc l u) w = ∑ y ∈ Y, p y * logN A l u y := by
    have one (y : Vec r) :
        push (Icc l u) (fun _ => 1) A.mulVec y = (fiber A (Icc l u) y).card := by
      simp [push,fiber]
    simp only [one,log_one,zero_mul,sum_const_zero,add_zero] at e
    exact e
  refine ⟨r,n,A,l,u,b,w,c,hw,m,fun q hq hf _ => ?_⟩
  rw [h]
  exact sub_le_sub_left (cardBound hq (fiber A (Icc l u) b)
    (fun x hx ne => mem_filter.mpr ⟨hx,Classical.byContradiction fun g => ne (hf x g)⟩)) _

def rate := max (log (2 * √constant)) (log 2)

theorem ratePos : 0 < rate := (log_pos (by norm_num : (1:ℝ) < 2)).trans_le (le_max_right _ _)

theorem upper (order : Prop) (k d : ℕ) {t : ℝ} (ht : t ∈ entropyLosses order k d) :
    t ≤ min k d * rate := by
  obtain ⟨r,n,A,l,u,b,p,⟨tu,_,rk,dm⟩,hp,hm,h⟩ := ht
  obtain ⟨q,hq,s,o,he⟩ := combinedEntropy tu hp hm
  have test := h q hq s (fun _ => o)
  have le : t ≤ min (rankCost A) (dimLoss (centralDim A l u b)) := by linarith
  have c : rankCost A ≤ k * rate :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rk) ratePos.le)
  have e : dimLoss (centralDim A l u b) ≤ d * rate :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans dm)) ratePos.le)
  rcases le_total k d with h|h
  · rw [min_eq_left h]; exact le.trans ((min_le_left _ _).trans c)
  rw [min_eq_right h]; exact le.trans ((min_le_right _ _).trans e)

end Mass.Worst
