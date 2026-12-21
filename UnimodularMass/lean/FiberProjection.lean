import BoxRound
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {p : Vec n → ℝ} {l u : Vec n} {b : Vec r}

theorem separating (V : Submodule ℝ (Param n)) :
    ∃ J : Finset (Fin n), J.card ≤ Module.finrank ℝ V ∧
      ∀ x ∈ V, (∀ i ∈ J, x i = 0) → x = 0 := by
  classical
  let f (i : Fin n) : V →ₗ[ℝ] ℝ := (LinearMap.proj i).comp V.subtype
  obtain ⟨s,sub,eq,li⟩ := exists_linearIndependent ℝ (Set.range f)
  letI := li.finite
  letI := Fintype.ofFinite s
  choose g hg using fun y : s => Set.mem_range.mp (sub y.property)
  let J := univ.image g
  refine ⟨J,card_image_le.trans ?_,fun x hx h => ?_⟩
  · have t := li.fintype_card_le_finrank
    rw [Module.finrank_linearMap] at t
    simpa using t
  let v : V := ⟨x,hx⟩
  have all (a : V →ₗ[ℝ] ℝ) (ha : a ∈ Submodule.span ℝ s) : a v = 0 := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      have e : f (g ⟨a,ha⟩) = a := hg _
      rw [← e]
      exact h _ (mem_image_of_mem _ (mem_univ _))
    | zero => rfl
    | add a b _ _ ha hb => simp [ha,hb]
    | smul c a _ ha => simp [ha]
  funext i
  apply all (f i)
  rw [eq]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem moveAtom (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b)
    {x y : Vec n} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (e : A *ᵥ y = A *ᵥ x) :
    p x • (liftV y - liftV x) ∈ vectorSpan ℝ (boxFiber A l u b) := by
  let z := bary (Icc l u) p
  have hz : z ∈ boxFiber A l u b := baryMem hp hm
  suffices h : z + p x • (liftV y - liftV x) ∈ boxFiber A l u b by
    simpa using vsub_mem_vectorSpan ℝ h hz
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · have t := single_le_sum (s := Icc l u) (f := fun v => ((v i:ℝ)-l i)*p v)
      (fun v hv => mul_nonneg (sub_nonneg.mpr (Int.cast_le.mpr ((mem_Icc.mp hv).1 i))) (hp.nn v)) hx
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hp.norm,mul_one] at t
    change (l i:ℝ) ≤ (∑ v ∈ Icc l u, (v i:ℝ)*p v) + p x*((y i:ℝ)-x i)
    linarith [mul_le_mul_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr ((mem_Icc.mp hy).1 i)) (hp.nn x)]
  · have t := single_le_sum (s := Icc l u) (f := fun v => ((u i:ℝ)-v i)*p v)
      (fun v hv => mul_nonneg (sub_nonneg.mpr (Int.cast_le.mpr ((mem_Icc.mp hv).2 i))) (hp.nn v)) hx
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hp.norm,mul_one] at t
    change (∑ v ∈ Icc l u, (v i:ℝ)*p v) + p x*((y i:ℝ)-x i) ≤ (u i:ℝ)
    linarith [mul_le_mul_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr ((mem_Icc.mp hy).2 i)) (hp.nn x)]
  change liftA A *ᵥ _ = _
  rw [mulVec_add,mulVec_smul,mulVec_sub,liftAction,liftAction,e,sub_self,smul_zero,add_zero]
  exact hz.2

theorem projection (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b) :
    ∃ J : Finset (Fin n), J.card ≤ centralDim A l u b ∧
      ∀ x ∈ Icc l u, p x ≠ 0 → ∀ y ∈ Icc l u, A *ᵥ y = A *ᵥ x →
        (∀ i ∈ J, y i = x i) → y = x := by
  obtain ⟨J,c,h⟩ := separating (vectorSpan ℝ (boxFiber A l u b))
  refine ⟨J,c,fun x hx nz y hy e d => ?_⟩
  have eq := h _ (moveAtom hp hm hx hy e) fun i hi => by simp [liftV,d _ hi]
  exact liftInjective (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left nz))
end Mass
