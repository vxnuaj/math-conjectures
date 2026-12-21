import SeriesJensen
noncomputable section
open Finset Matrix Real Filter
open scoped Topology Matrix
namespace Mass.Counting
variable {r n : ℕ}

theorem signedTransfer (p g : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y)
    (norm : HasSum p 1) (b : Vec r)
    (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (M : ℝ)
    (finite : ∀ (T : Finset (Vec r)) (q : Vec r → ℝ),
      (∀ y ∈ T, 0 < p y ∧ 0 < q y) → (∑ y ∈ T, q y) = 1 →
      (∀ j, ∑ y ∈ T, (y j:ℝ)*q y = (b j:ℝ)) → exp (∑ y ∈ T, g y*q y) ≤ M) :
    0 < M ∧ Summable (fun y => max (g y*p y) 0) ∧
    ∀ v, HasSum (fun y => g y*p y) v → exp v ≤ M := by
  let w := fun y : Vec r => ((1:ℝ),liftV y)
  have h : HasSum (fun y => p y • w y) ((1:ℝ),liftV b) := by
    have t : HasSum (fun y => p y • liftV y) (liftV b) := by
      change Tendsto (fun s : Finset (Vec r) => ∑ y ∈ s, p y • liftV y) atTop (𝓝 (liftV b))
      apply tendsto_pi_nhds.mpr
      intro j
      simp only [Finset.sum_apply,Pi.smul_apply,liftV,smul_eq_mul,mul_comm (p _)]
      exact mean j
    simpa only [w,Prod.smul_mk,smul_eq_mul,mul_one] using norm.prodMk t
  have bound (ε : ℝ) (ep : 0 < ε) :
      ∀ᶠ S : Finset (Vec r) in atTop, 0 < M ∧ ∑ y ∈ S, g y*p y ≤ log M + ε := by
    filter_upwards [correct w p pos h g ep] with S hs
    obtain ⟨T,q,sup,E,hi⟩ := hs
    have eq := congrArg Prod.fst E
    simp only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,w,mul_one] at eq
    have m (j) := congrArg (fun x : ℝ × Param r => x.2 j) E
    simp only [Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,w,liftV,smul_eq_mul,
      mul_comm (q _)] at m
    have e := finite T q sup eq m
    exact ⟨(exp_pos _).trans_le e,hi.trans (add_le_add_left
      (by simpa only [log_exp] using log_le_log (exp_pos _) e) _)⟩
  obtain ⟨T,ht⟩ := eventually_atTop.mp (bound 1 one_pos)
  refine ⟨(ht _ le_rfl).1,?_,fun v hv => ?_⟩
  · let f := fun y => g y * p y
    let F := fun y => max (f y) 0
    apply summable_of_sum_le (f := F) (fun _ => le_max_right _ _)
      (c := log M + 1 + ∑ y ∈ T, (F y - f y))
    intro U
    let V := U.filter fun y => 0 ≤ f y
    have eq : ∑ y ∈ U, F y = ∑ y ∈ V, F y :=
      (sum_subset (filter_subset _ _) fun y hy h' =>
        max_eq_right (le_of_not_ge fun d => h' (mem_filter.mpr ⟨hy,d⟩))).symm
    rw [eq]
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := T))
      (fun i _ _ => le_max_right _ _)) ?_
    have e : ∑ y ∈ V ∪ T, (F y - f y) = ∑ y ∈ T, (F y - f y) := by
      refine (sum_subset subset_union_right fun y hy d => ?_).symm
      exact sub_eq_zero.mpr (max_eq_left (mem_filter.mp ((mem_union.mp hy).resolve_right d)).2)
    rw [sum_sub_distrib] at e
    have h' : ∑ y ∈ V ∪ T, f y ≤ log M + 1 := (ht (V ∪ T) subset_union_right).2
    linarith
  · rw [← le_log_iff_exp_le (ht _ le_rfl).1] 
    exact le_of_forall_pos_le_add fun ε ep => le_of_tendsto hv ((bound ε ep).mono fun _ h' => h'.2)
end Mass.Counting
