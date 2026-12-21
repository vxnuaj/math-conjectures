import Approx
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.Convex.KreinMilman

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
open Filter Set Matrix
open scoped Topology Matrix
namespace Mass

variable {r n : ℕ}

theorem rowMinor {ι : Type} [Finite ι] (B : Matrix ι (Fin n) ℝ)
    (h : Function.Injective B.mulVec) :
    ∃ f : Fin n → ι, (B.submatrix f id).det ≠ 0 := by
  classical
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent ℝ (Set.range B.row)
  have fs := (finite_range B.row).subset hs
  letI := fs.fintype
  have e : Set.range (fun i : s => i.1) = s := by ext; simp
  have size : Fintype.card (Fin n) = Fintype.card s := by
    rw [← finrank_span_eq_card (Matrix.mulVec_injective_iff.mp h),
      ← B.rank_eq_finrank_span_cols, B.rank_eq_finrank_span_row, ← he,
      ← finrank_span_eq_card hl, e]
  let g := Fintype.equivOfCardEq size
  choose f hf using fun i => hs (g i).property
  refine ⟨f, ?_⟩
  have el : (B.submatrix f id)ᵀ.col = (fun i : s => i.1) ∘ g := by
    rw [col_transpose]
    funext i
    exact hf i
  have inj := Matrix.mulVec_injective_iff.mpr (el.symm ▸ hl.comp g g.injective :
    LinearIndependent ℝ (B.submatrix f id)ᵀ.col)
  rw [← det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero

theorem integralSolution {ι : Type} [Finite ι] (B : Matrix ι (Fin n) ℤ)
    (tu : B.IsTotallyUnimodular) (v : Fin n → ℝ) (b : ι → ℤ)
    (eq : (B.map Int.cast) *ᵥ v = fun j => (b j : ℝ))
    (inj : Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ z : Vec n, (fun i => (z i : ℝ)) = v := by
  classical
  obtain ⟨f,hf⟩ := rowMinor _ inj
  let C := B.submatrix f id
  let φ := Int.castRingHom ℝ
  have nz : C.det ≠ 0 := by
    intro e
    apply hf
    change (φ.mapMatrix C).det = 0
    rw [← φ.map_det, e, map_zero]
  have hu : IsUnit C.det := by
    obtain ⟨s,h⟩ := (Matrix.isTotallyUnimodular_iff_fintype B).mp tu (Fin n) f id
    change (s : ℤ) = C.det at h
    rw [← h] at nz ⊢
    cases s with
    | zero => exact (nz rfl).elim
    | neg => exact isUnit_one.neg
    | pos => exact isUnit_one
  let z := C⁻¹ *ᵥ (b ∘ f)
  have cz : C *ᵥ z = b ∘ f := by
    rw [show z = _ from rfl, mulVec_mulVec, mul_nonsing_inv C hu, one_mulVec]
  refine ⟨z, ?_⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (φ.mapMatrix C)).mpr (isUnit_iff_ne_zero.mpr hf))
  funext i
  have a := φ.map_mulVec C z i
  rw [cz] at a
  exact a.symm.trans (congrFun eq (f i)).symm



def liftV (z : Vec n) : Fin n → ℝ := fun i => z i

def boxFiber (A : Mat r n) (l u : Vec n) (b : Vec r) :=
  Set.Icc (liftV l) (liftV u) ∩ {x | liftA A *ᵥ x = liftV b}

variable {A : Mat r n} {l u : Vec n} {b : Vec r} {x : Fin n → ℝ}

theorem boxCompact (A : Mat r n) (l u : Vec n) (b : Vec r) :
    IsCompact (boxFiber A l u b) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_const.matrix_mulVec continuous_id)
    continuous_const)

theorem boxConvex (A : Mat r n) (l u : Vec n) (b : Vec r) :
    Convex ℝ (boxFiber A l u b) :=
  (convex_Icc _ _).inter ((convex_singleton (liftV b)).linear_preimage (liftA A).mulVecLin)

theorem boxExtreme (hx : x ∈ (boxFiber A l u b).extremePoints ℝ)
    (d : Fin n → ℝ) (hd : liftA A *ᵥ d = 0)
    (hz : ∀ i, x i = liftV l i ∨ x i = liftV u i → d i = 0) : d = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, liftV l i ≤ x i + t*d i ∧ x i + t*d i ≤ liftV u i := by
    apply eventually_all.mpr
    intro i
    have a := hx.1.1.1 i
    have c := hx.1.1.2 i
    by_cases e : x i = liftV l i ∨ x i = liftV u i
    · simp [hz i e, a, c]
    have f : Tendsto (fun t : ℝ => x i + t*d i) (𝓝 0) (𝓝 (x i)) := by
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (d i) |>.const_add (x i)
    exact (f.eventually_const_lt (lt_of_le_of_ne a fun w => e (.inl w.symm))).and
      (f.eventually_lt_const (lt_of_le_of_ne c fun w => e (.inr w))) |>.mono
        fun _ h => ⟨h.1.le,h.2.le⟩
  have mem : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ boxFiber A l u b := by
    filter_upwards [he] with t ht
    refine ⟨⟨fun i => (ht i).1, fun i => (ht i).2⟩, ?_⟩
    change liftA A *ᵥ (x + t • d) = liftV b
    rw [mulVec_add, mulVec_smul, hd, smul_zero, add_zero]
    exact hx.1.2
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using
    (tendsto_id (α := ℝ) (x := 𝓝 0)).neg
  obtain ⟨t,⟨ht,hn⟩,hne⟩ := (((mem.and (neg.eventually mem)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have e : x + t • d = x := hx.2 ht hn (by
    refine ⟨1/2,1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  exact (smul_eq_zero.mp (add_eq_left.mp e)).resolve_left hne

theorem vertex (tu : A.IsTotallyUnimodular)
    (hx : x ∈ (boxFiber A l u b).extremePoints ℝ) :
    ∃ z : Vec n, liftV z = x := by
  classical
  let J := {i : Fin n // x i = liftV l i ∨ x i = liftV u i}
  let g : Fin r ⊕ J → Fin r ⊕ Fin n := Sum.map id Subtype.val
  let B := (A.fromRows (1 : Mat n n)).submatrix g id
  have ht : B.IsTotallyUnimodular := tu.fromRows_one.submatrix _ _
  let C : Matrix (Fin r ⊕ J) (Fin n) ℝ := B.map Int.cast
  have a (v : Fin n → ℝ) (i : Fin r) : (C *ᵥ v) (.inl i) = (liftA A *ᵥ v) i := rfl
  have c (v : Fin n → ℝ) (i : J) : (C *ᵥ v) (.inr i) = v i := by
    change (((1 : Mat n n).map Int.cast) *ᵥ v) i.val = v i.val
    have e : (1 : Mat n n).map (Int.cast : ℤ → ℝ) = 1 := by
      ext j k
      simp [Matrix.one_apply]
    rw [e, one_mulVec]
  have inj : Function.Injective C.mulVec := by
    intro v w e
    apply sub_eq_zero.mp
    apply boxExtreme hx
    · rw [mulVec_sub, sub_eq_zero]
      exact funext fun i => congrFun e (.inl i)
    · intro i hi
      exact sub_eq_zero.mpr (by simpa only [c] using congrFun e (.inr ⟨i,hi⟩))
  have im (i : Fin r ⊕ J) : ∃ k : ℤ, (C *ᵥ x) i = k := by
    cases i with
    | inl i => exact ⟨b i, congrFun (show liftA A *ᵥ x = liftV b from hx.1.2) i⟩
    | inr i =>
      rw [c]
      exact i.property.elim (fun e => ⟨l i,e⟩) (fun e => ⟨u i,e⟩)
  choose k hk using im
  exact integralSolution B ht x k (funext hk) inj


theorem liftAction (A : Mat r n) (z : Vec n) :
    liftA A *ᵥ liftV z = liftV (A *ᵥ z) :=
  funext fun i => ((Int.castRingHom ℝ).map_mulVec A z i).symm

theorem liftInjective : Function.Injective (liftV (n := n)) := by
  intro y z e
  ext i
  exact Int.cast_injective (α := ℝ) (congrFun e i)

theorem liftBox (z : Vec n) :
    liftV z ∈ boxFiber A l u b ↔ z ∈ fiber A (Finset.Icc l u) b := by
  have lt (v w : Vec n) : liftV v ≤ liftV w ↔ v ≤ w := by
    simp only [Pi.le_def, liftV, Int.cast_le]
  simp only [boxFiber, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, lt, liftAction,
    liftInjective.eq_iff, fiber, Finset.mem_filter, Finset.mem_Icc]

theorem integralHull (tu : A.IsTotallyUnimodular) (l u : Vec n) (b : Vec r) :
    convexHull ℝ (liftV '' (↑(fiber A (Finset.Icc l u) b) : Set (Vec n))) = boxFiber A l u b := by
  apply le_antisymm
  · apply convexHull_min _ (boxConvex A l u b)
    rintro _ ⟨z,hz,rfl⟩
    exact (liftBox z).mpr hz
  · have h : (boxFiber A l u b).extremePoints ℝ ⊆
        liftV '' (↑(fiber A (Finset.Icc l u) b) : Set (Vec n)) := by
      intro y hy
      obtain ⟨z,rfl⟩ := vertex tu hy
      exact ⟨z,(liftBox z).mp hy.1,rfl⟩
    have cl := ((Finset.finite_toSet (fiber A (Finset.Icc l u) b)).image liftV).isCompact_convexHull ℝ
    exact (closure_convexHull_extremePoints (boxCompact A l u b) (boxConvex A l u b)) ▸
      closure_minimal (convexHull_mono h) cl.isClosed

theorem feasible (tu : A.IsTotallyUnimodular) (hx : x ∈ boxFiber A l u b) :
    (fiber A (Finset.Icc l u) b).Nonempty := by
  obtain ⟨v,hv⟩ := (boxCompact A l u b).extremePoints_nonempty ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := vertex tu hv
  exact ⟨z,(liftBox z).mp hv.1⟩


theorem centerFeasible (tu : A.IsTotallyUnimodular) (le : l ≤ u)
    (eq : A *ᵥ (l+u) = b+b) : (fiber A (Finset.Icc l u) b).Nonempty := by
  apply feasible (x := (1/2:ℝ) • liftV (l+u)) tu
  constructor
  · constructor <;> intro i <;> have a : (l i : ℝ) ≤ u i := by exact_mod_cast le i
    all_goals simp only [Pi.smul_apply, smul_eq_mul, liftV, Pi.add_apply, Int.cast_add]; linarith
  · change liftA A *ᵥ _ = liftV b
    rw [Matrix.mulVec_smul, liftAction, eq]
    ext i
    simp [liftV]
    ring

theorem centralBox (tu : A.IsTotallyUnimodular) (eq : A *ᵥ (l+u) = b+b) (y : Vec r) :
    (fiber A (Finset.Icc l u) y).card ≤ (fiber A (Finset.Icc l u) b).card := by
  let C := fun s : Finset (Vec n) => ∃ v w : Vec n, s = Finset.Icc v w ∧ A *ᵥ (v+w) = b+b
  refine central A b C ?_ ?_ y _ ⟨l,u,rfl,eq⟩
  · rintro _ ⟨v,w,rfl,e⟩ h
    exact centerFeasible tu (Finset.nonempty_Icc.mp h) e
  · rintro _ ⟨v,w,rfl,e⟩ d hd
    refine ⟨v ⊔ (v+d), w ⊓ (w+d), ?_, ?_⟩
    · ext z
      simp only [cut, Finset.mem_filter, Finset.mem_Icc, sup_le_iff, le_inf_iff,
        le_sub_iff_add_le, sub_le_iff_le_add]
      tauto
    · have id : v ⊔ (v+d) + (w ⊓ (w+d)) = v+w+d := by
        ext i
        simp only [Pi.add_apply, Pi.sup_apply, Pi.inf_apply]
        omega
      rw [id, mulVec_add, e, hd, add_zero]

end Mass
