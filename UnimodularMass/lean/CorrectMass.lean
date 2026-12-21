import RankJensen
noncomputable section
open Finset Matrix Real Filter
open scoped Topology Matrix
namespace Mass.Counting

/-- A summable positive combination in a finite-dimensional space admits arbitrarily
small, finitely supported corrections to its partial sums, using only the original
positive support. The last condition controls any prescribed real observable. -/
theorem correct {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (w : ι → V) (p : ι → ℝ) (pos : ∀ i, 0 ≤ p i)
    {z : V} (h : HasSum (fun i => p i • w i) z) (g : ι → ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ S : Finset ι in atTop, ∃ (T : Finset ι) (q : ι → ℝ),
      (∀ y ∈ T, 0 < p y ∧ 0 < q y) ∧ (∑ y ∈ T, q y • w y) = z ∧
      ∑ y ∈ S, g y * p y ≤ ∑ y ∈ T, g y * q y + ε := by
  classical
  obtain ⟨s,sub,eq,li⟩ := exists_linearIndependent ℝ (w '' {i | 0 < p i})
  letI := li.finite
  letI := Fintype.ofFinite s
  choose f fp fw using fun i : s => Set.mem_image _ _ _ |>.mp (sub i.property)
  let W := Submodule.span ℝ (Set.range (fun i : s => i.val))
  have we : W = Submodule.span ℝ (w '' {i | 0 < p i}) := by
    unfold W; rw [Subtype.range_coe]; exact eq
  have sm (S : Finset ι) : (∑ i ∈ S, p i • w i) ∈ W := by
    apply Submodule.sum_mem
    intro y _
    rcases (pos y).eq_or_lt with e|e
    · rw [← e,zero_smul]; exact W.zero_mem
    apply W.smul_mem
    rw [we]
    exact Submodule.subset_span ⟨y,e,rfl⟩
  have hz : z ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall sm)
  let R (S : Finset ι) : W := ⟨z-∑ i ∈ S, p i • w i, W.sub_mem hz (sm S)⟩
  have rl : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    simpa only [sub_self] using! (tendsto_const_nhds (x := z)).sub h
  let b := Module.Basis.span li
  let d (S) := b.equivFun (R S)
  have dl : Tendsto d atTop (𝓝 0) := by
    have c := b.equivFun.toLinearMap.continuous_of_finiteDimensional
    simpa using! (c.tendsto 0).comp rl
  let D (S) (y) := ∑ i : s, if y = f i then d S i else 0
  have dz (y) : Tendsto (fun S => D S y) atTop (𝓝 0) := by
    have H := tendsto_finsetSum (s := univ) (f := fun i S => if y = f i then d S i else 0)
      (a := fun _ => (0:ℝ)) (x := (atTop : Filter (Finset ι))) (by
        intro i _
        by_cases e : y = f i
        · simp only [if_pos e]; exact tendsto_pi_nhds.mp dl i
        simp only [if_neg e]; exact tendsto_const_nhds)
    simpa only [sum_const_zero] using H
  let T := univ.image f
  have off (S) (y) (hy : y ∉ T) : D S y = 0 :=
    sum_eq_zero fun i hi => if_neg fun e => hy (mem_image.mpr ⟨i,hi,e.symm⟩)
  have ge : Tendsto (fun S => ∑ i : s, g (f i) * d S i) atTop (𝓝 0) := by
    have t := tendsto_finsetSum (s := univ)
      (fun i _ => (tendsto_pi_nhds.mp dl i).const_mul (g (f i)))
    simpa using t
  have gt : ∀ᶠ S in atTop, ∀ y ∈ T, -p y < D S y := by
    apply (eventually_all_finset T).mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (dz _).eventually_const_lt (neg_neg_of_pos (fp i))
  filter_upwards [gt,eventually_ge_atTop T,ge.eventually_const_lt (neg_neg_of_pos ep)] with S good subT small
  let q y := p y + D S y
  let Y := S.filter (fun y => 0 < p y)
  have inc (i) : f i ∈ Y :=
    mem_filter.mpr ⟨subT (mem_image_of_mem _ (mem_univ _)),fp i⟩
  refine ⟨Y,q,fun y hy => ⟨(mem_filter.mp hy).2,?_⟩,?_,?_⟩
  · by_cases e : y ∈ T
    · unfold q; linarith [good y e]
    simpa only [q,off S y e,add_zero] using (mem_filter.mp hy).2
  · have sum : ∑ y ∈ Y, p y • w y = ∑ y ∈ S, p y • w y :=
      sum_subset (filter_subset _ _) fun y hy h' => by
        rw [le_antisymm (le_of_not_gt fun e => h' (mem_filter.mpr ⟨hy,e⟩)) (pos y),zero_smul]
    have a : ∑ y ∈ Y, D S y • w y = z - ∑ i ∈ S, p i • w i := by
      simp only [D,sum_smul,ite_smul,zero_smul]
      rw [sum_comm]
      simp only [sum_ite_eq',inc,if_true,fw]
      have e := congrArg (fun x : W => x.val) (b.sum_repr (R S))
      simp only [Submodule.coe_sum,SetLike.val_smul, b,Module.Basis.span_apply] at e
      simpa only [d,b,Module.Basis.equivFun_apply] using e
    simp only [q,add_smul,sum_add_distrib,sum,a,add_sub_cancel]
  have sum : ∑ y ∈ Y, g y * p y = ∑ y ∈ S, g y * p y :=
    sum_subset (filter_subset _ _) fun y hy h' => by
      rw [le_antisymm (le_of_not_gt fun e => h' (mem_filter.mpr ⟨hy,e⟩)) (pos y),mul_zero]
  have a : ∑ y ∈ Y, g y * D S y = ∑ i : s, g (f i) * d S i := by
    simp only [D,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]; simp only [sum_ite_eq',inc,if_true]
  simp only [q,mul_add,sum_add_distrib,sum,a]
  linarith

end Mass.Counting
