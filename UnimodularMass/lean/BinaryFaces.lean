import DimensionLocal
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {L U : Vec n}

theorem hullSubset (A : Mat r n) (L U : Vec n) (b : Vec r) :
    convexHull ℝ (liftV '' (↑(fiber A (Icc L U) b) : Set (Vec n))) ⊆ boxFiber A L U b := by
  apply convexHull_min _ (boxConvex A L U b)
  rintro _ ⟨z,hz,rfl⟩
  exact (liftBox z).mpr hz

theorem cutFace (l : 0 ≤ L) (u : U ≤ 1) (A : Mat r n) (b : Vec r) :
    IsExtreme ℝ (boxFiber A 0 1 b) (boxFiber A L U b) := by
  constructor
  · intro x hx
    refine ⟨⟨fun i => le_trans ?_ (hx.1.1 i),fun i => le_trans (hx.1.2 i) ?_⟩,hx.2⟩
    · exact Int.cast_le.mpr (l i)
    exact Int.cast_le.mpr (u i)
  intro x hx y hy z hz h
  obtain ⟨a,c,ha,hc,tot,rfl⟩ := h
  refine ⟨⟨?_,?_⟩,hx.2⟩
  · intro i
    have h1 := hx.1.1 i
    have h2 := hy.1.2 i
    have g := hz.1.1 i
    simp only [liftV,Pi.zero_apply,Pi.one_apply,Int.cast_zero,Int.cast_one,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 g ⊢
    by_cases e : L i ≤ 0
    · exact le_trans (Int.cast_nonpos.mpr e) h1
    have ge : 1 ≤ (L i:ℝ) := by exact_mod_cast (show 1 ≤ L i by omega)
    have hi := u i
    change U i ≤ 1 at hi
    have g' := hz.1.2 i
    have v : (L i:ℝ) ≤ U i := le_trans g g'
    have w : (L i:ℝ) ≤ 1 := v.trans (by exact_mod_cast hi)
    by_contra! t
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le,mul_lt_mul_of_pos_left (t.trans_le w) ha]
  · intro i
    have h1 := hx.1.2 i
    have h2 := hy.1.1 i
    have g := hz.1.2 i
    simp only [liftV,Pi.zero_apply,Pi.one_apply,Int.cast_zero,Int.cast_one,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2 g ⊢
    by_cases e : 1 ≤ U i
    · exact le_trans h1 (by exact_mod_cast e)
    have le : (U i:ℝ) ≤ 0 := by exact_mod_cast (show U i ≤ 0 by omega)
    have v : (L i:ℝ) ≤ U i := le_trans (hz.1.1 i) g
    have w : 0 ≤ (U i:ℝ) := le_trans (by exact_mod_cast (show 0 ≤ L i from l i)) v
    by_contra! t
    nlinarith [mul_pos ha (w.trans_lt t),mul_nonneg hc.le h2]

/-- A binary section that equals the convex hull of any set of its integer
points remains integral in all integer subboxes. -/
theorem binaryBox {V : Set (Vec n)}
    (hv : boxFiber A 0 1 b = convexHull ℝ (liftV '' V)) :
    BoxIntegral A 0 1 b := by
  intro l u hl hu
  apply le_antisymm (hullSubset _ _ _ _)
  have incl : (boxFiber A l u b).extremePoints ℝ ⊆
      liftV '' (↑(fiber A (Icc l u) b) : Set (Vec n)) := by
    intro y hy
    have h := (cutFace hl hu A b).extremePoints_subset_extremePoints hy
    rw [hv] at h
    obtain ⟨x,_,rfl⟩ := extremePoints_convexHull_subset h
    exact ⟨x,(liftBox x).mp hy.1,rfl⟩
  have cl := ((finite_toSet (fiber A (Icc l u) b)).image liftV).isCompact_convexHull ℝ
  exact (closure_convexHull_extremePoints (boxCompact A l u b) (boxConvex A l u b)) ▸
    closure_minimal (convexHull_mono incl) cl.isClosed

end Mass.Examples
