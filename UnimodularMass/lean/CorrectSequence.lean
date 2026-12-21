import EntropySeries
noncomputable section
open Finset Matrix Real Filter
open scoped Topology Matrix
namespace Mass.Discrete

/-- A sequential dominated variant of Counting.correct. The mass corrections use
one fixed finite set. All components of the vector of moments are preserved. -/
theorem repairSequence {ι V : Type} [Countable ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (w : ι → V) (p : ι → ℝ) (pos : ∀ i, 0 ≤ p i)
    {z : V} (h : HasSum (fun i => p i • w i) z) :
    ∃ (Y : ℕ → Finset ι) (q : ℕ → ι → ℝ),
      (∀ k, ∀ x ∈ Y k, 0 < p x ∧ 0 < q k x) ∧
      (∀ k, ∀ x ∉ Y k, q k x = 0) ∧ (∀ k x, q k x ≤ 2*p x) ∧
      (∀ k, ∑ x ∈ Y k, q k x • w x = z) ∧
      ∀ x, Tendsto (fun k => q k x) atTop (𝓝 (p x)) := by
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
  have gt : ∀ᶠ S in atTop, ∀ y ∈ T, -p y < D S y ∧ D S y < p y := by
    apply (eventually_all_finset T).mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ((dz _).eventually_const_lt (neg_neg_of_pos (fp i))).and
      ((dz _).eventually_lt_const (fp i))
  let Y (S : Finset ι) := S.filter (fun y => 0 < p y)
  let q (S) (y) := if y ∈ Y S then p y + D S y else 0
  obtain ⟨N,cofinal,good⟩ := exists_seq_forall_of_frequently
    ((gt.and (eventually_ge_atTop T)).frequently)
  refine ⟨Y ∘ N,q ∘ N,?_,fun _ _ e => if_neg e,?_,?_,?_⟩
  · intro k y hy
    have py := (mem_filter.mp hy).2
    refine ⟨py,?_⟩
    simp only [Function.comp_apply,q,if_pos (show y ∈ Y (N k) from hy)]
    by_cases e : y ∈ T
    · linarith [((good k).1 y e).1]
    simpa only [off _ y e,add_zero] using py
  · intro k y
    simp only [Function.comp_apply,q]
    split
    · by_cases e : y ∈ T
      · linarith [((good k).1 y e).2]
      rw [off _ y e]; linarith [pos y]
    exact mul_nonneg (by norm_num) (pos _)
  · intro k
    let S := N k
    have inc (i) : f i ∈ Y S :=
      mem_filter.mpr ⟨(good k).2 (mem_image_of_mem _ (mem_univ _)),fp i⟩
    change ∑ y ∈ Y S, q S y • w y = z
    rw [sum_congr rfl (g := fun y => (p y + D S y) • w y) (fun y hy => by simp only [q,if_pos hy])]
    have sum : ∑ y ∈ Y S, p y • w y = ∑ y ∈ S, p y • w y :=
      sum_subset (filter_subset _ _) fun y hy h' => by
        rw [le_antisymm (le_of_not_gt fun e => h' (mem_filter.mpr ⟨hy,e⟩)) (pos y),zero_smul]
    have a : ∑ y ∈ Y S, D S y • w y = z - ∑ i ∈ S, p i • w i := by
      simp only [D,sum_smul,ite_smul,zero_smul]
      rw [sum_comm]
      simp only [sum_ite_eq',inc,if_true,fw]
      have e := congrArg (fun x : W => x.val) (b.sum_repr (R S))
      simp only [Submodule.coe_sum,SetLike.val_smul, b,Module.Basis.span_apply] at e
      simpa only [d,b,Module.Basis.equivFun_apply] using e
    simp only [add_smul,sum_add_distrib,sum,a,add_sub_cancel]
  intro y
  rcases (pos y).eq_or_lt with e|py
  · simp [q,Y,← e]
  have l2 := ((dz y).comp cofinal).const_add (p y)
  rw [add_zero] at l2
  apply l2.congr'
  filter_upwards [cofinal.eventually (eventually_ge_atTop ({y} : Finset ι))] with k hk
  exact (if_pos (show y ∈ Y (N k) from mem_filter.mpr ⟨hk (mem_singleton_self y),py⟩)).symm

end Mass.Discrete
