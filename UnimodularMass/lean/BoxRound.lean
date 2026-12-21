import FlatFiber
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {p : Vec n → ℝ}

/-- Only the central fiber, cut by bounded integer sub-boxes, has to be integral. -/
def BoxIntegral (A : Mat r n) (l u : Vec n) (b : Vec r) : Prop :=
  ∀ L U : Vec n, l ≤ L → U ≤ u →
    convexHull ℝ (liftV '' (↑(fiber A (Icc L U) b) : Set (Vec n))) = boxFiber A L U b

theorem boxOfTU (tu : A.IsTotallyUnimodular) : BoxIntegral A l u b :=
  fun L U _ _ => integralHull tu L U b

def bary (B : Finset (Vec n)) (p : Vec n → ℝ) : Param n :=
  fun i => ∑ x ∈ B, (x i:ℝ)*p x

theorem baryMem (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b) :
    bary (Icc l u) p ∈ boxFiber A l u b := by
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · change (l i:ℝ) ≤ ∑ x ∈ Icc l u, (x i:ℝ)*p x
    exact le_trans (le_of_eq (by rw [← mul_sum,hp.norm,mul_one]))
      (sum_le_sum (f := fun x => (l i:ℝ)*p x) fun x hx =>
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((mem_Icc.mp hx).1 i)) (hp.nn _))
  · change (∑ x ∈ Icc l u, (x i:ℝ)*p x) ≤ u i
    refine le_trans (sum_le_sum (g := fun x => (u i:ℝ)*p x) (fun x hx =>
        mul_le_mul_of_nonneg_right (Int.cast_le.mpr ((mem_Icc.mp hx).2 i)) (hp.nn _))) ?_
    rw [← mul_sum,hp.norm,mul_one]
  change liftA A *ᵥ _ = _
  ext j
  change _ = (b j:ℝ)
  rw [← hm j]
  have eq (x) : ((A *ᵥ x) j:ℝ) = ∑ i, liftA A j i * (x i:ℝ) := by simp [mulVec,dotProduct,liftA]
  simp only [bary,mulVec,dotProduct,mul_sum]
  change _ = ∑ x ∈ Icc l u, ((A *ᵥ x) j:ℝ)*p x
  simp only [eq,sum_mul,mul_assoc]
  rw [sum_comm]

theorem decomposition (integral : BoxIntegral A l u b) {z : Param n}
    (hz : z ∈ boxFiber A l u b) :
    ∃ q, OnSet (Icc l u) q ∧ (∀ x, A *ᵥ x ≠ b → q x = 0) ∧
      bary (Icc l u) q = z ∧
      ∀ x, q x ≠ 0 → ∀ i, ⌊z i⌋ ≤ x i ∧ x i ≤ ⌈z i⌉ := by
  classical
  let L i := ⌊z i⌋
  let U i := ⌈z i⌉
  have lo : l ≤ L := fun i => Int.le_floor.mpr (hz.1.1 i)
  have hi : U ≤ u := fun i => Int.ceil_le.mpr (hz.1.2 i)
  let S := fiber A (Icc L U) b
  have h : z ∈ convexHull ℝ (↑(S.image liftV) : Set (Param n)) := by
    rw [coe_image,integral L U lo hi]
    exact ⟨⟨fun i => Int.floor_le _,fun i => Int.le_ceil _⟩,hz.2⟩
  obtain ⟨w,nn,norm,e⟩ := Finset.mem_convexHull'.mp h
  rw [sum_image liftInjective.injOn] at norm e
  let q (x : Vec n) := if x ∈ S then w (liftV x) else 0
  have sub : S ⊆ Icc l u := (filter_subset _ _).trans (Icc_subset_Icc lo hi)
  have sums (f : Vec n → ℝ) : ∑ x ∈ Icc l u, f x * q x =
      ∑ x ∈ S, f x * w (liftV x) := by
    simp only [q,mul_ite,mul_zero,← sum_filter]
    rw [show ((Icc l u).filter fun x => x ∈ S) = S by
      ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => sub h)]
  refine ⟨q,⟨fun x => ?_,fun x hx => if_neg (mt (fun h => sub h) hx),?_⟩,
    fun x hx => if_neg (fun h : x ∈ S => hx (mem_filter.mp h).2),?_,?_⟩
  · unfold q; split
    · rename_i h; exact nn _ (mem_image_of_mem _ h)
    exact le_rfl
  · simpa only [one_mul,norm] using sums (fun _ => 1)
  · funext i
    refine (sums (fun x => (x i:ℝ))).trans ?_
    have t := congrFun e i
    simp only [Finset.sum_apply,Pi.smul_apply,liftV,smul_eq_mul] at t
    simpa only [mul_comm (w _)] using t
  intro x h i
  have m : x ∈ S := Classical.byContradiction fun d => h (if_neg d)
  have E := mem_Icc.mp (mem_filter.mp m).1
  exact ⟨E.1 i,E.2 i⟩

end Mass
