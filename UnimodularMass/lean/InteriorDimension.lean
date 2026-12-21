import Integrable
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {S : Set (Param n)}

/-- One point in the open binary cube suffices for any section between the
binary section and the full affine solution space. -/
theorem sectionDim (small : boxFiber A 0 1 b ⊆ S)
    (large : ∀ x ∈ S, liftA A *ᵥ x = liftV b)
    {x : Param n} (int : ∀ i, 0 < x i ∧ x i < 1) (eq : liftA A *ᵥ x = liftV b) :
    (liftA A).rank + Module.finrank ℝ (vectorSpan ℝ S) = n := by
  have ker : vectorSpan ℝ S = LinearMap.ker (liftA A).mulVecLin := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_vsub.mp hz
      change liftA A *ᵥ (u - v) = 0
      rw [mulVec_sub,large u hu,large v hv,sub_self]
    intro z hz
    change liftA A *ᵥ z = 0 at hz
    have xs : x ∈ S := small ⟨⟨fun i => by simpa [liftV] using (int i).1.le,
      fun i => by simpa [liftV] using (int i).2.le⟩,eq⟩
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < x i + t * z i ∧ x i + t * z i < 1 := by
      apply eventually_all.mpr
      intro i
      have h : Tendsto (fun t : ℝ => x i + t * z i) (𝓝 0) (𝓝 (x i)) := by
        simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).mul_const (z i)).const_add (x i)
      exact (h.eventually_const_lt (int i).1).and (h.eventually_lt_const (int i).2)
    obtain ⟨t,pos,h⟩ := ev.exists_gt
    have hs : x + t • z ∈ S := by
      apply small
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
      · simpa [liftV] using (h i).1.le
      · simpa [liftV] using (h i).2.le
      rw [Set.mem_setOf_eq,mulVec_add,mulVec_smul,hz,smul_zero,add_zero,eq]
    apply (Submodule.smul_mem_iff _ pos.ne').mp
    simpa using vsub_mem_vectorSpan ℝ hs xs
  rw [ker,rank,LinearMap.finrank_range_add_finrank_ker]
  simp

end Mass
