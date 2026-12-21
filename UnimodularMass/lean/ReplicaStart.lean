import ReplicaMinimum

noncomputable section
open Matrix Finset Real Filter
open scoped Matrix Topology
namespace Mass.Replicas
variable {n k r : ℕ} {l u : Vec n} {p : Fin n → Law} {A : Mat r n}
  {b : Vec r} (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) (hb : Central A p b)
include h tu hb

/-- The aggregate-fiber minimum, attained by a unique positive tilt with
all copy means prescribed and signed marginal convex comparisons. -/
theorem minimizer (k : ℕ) :
    ∃ q : Sheet n k → ℝ, Feasible A p l u b q ∧ kl A p l u b q = D A p l u b k ∧
      (∀ f : Sheet n k → ℝ, Feasible A p l u b f →
        D A p l u b k ≤ kl A p l u b f ∧ (kl A p l u b f = D A p l u b k → f = q)) ∧
      (∃ (γ : ℝ) (a : Param n), ∀ x ∈ pool A k l u b,
        0 < q x ∧ q x = base p x * exp (γ + a ⬝ᵥ liftV (total x))) ∧
      (∀ (i : Fin n) (j : Fin k) (g : ℝ → ℝ), ConvexOn ℝ Set.univ g →
        ∑ x ∈ pool A k l u b, g (x i j) * q x ≤ ∑ t ∈ Icc (l i) (u i), g t * (p i).p t) := by
  obtain ⟨a,m⟩ := existsTilt h tu hb k
  rw [optimum tu hb m]
  refine ⟨law h A b k a,feasible tu hb m,value tu hb m,
    fun _ f => ⟨compare tu hb m f,unique tu hb m f⟩,⟨_,a,fun x hx =>
      ⟨lawPos tu hb h a hx,affine tu hb h a hx⟩⟩,?_⟩
  intro i j g hg
  exact le_trans (le_of_eq (sum_congr rfl fun x hx => by rw [onFiber h a hx]))
    (order tu hb m i j hg)

theorem start (k : ℕ) :
    0 ≤ D A p l u b k ∧ D A p l u b k ≤ ∑ i, log (k * ((u i:ℝ) - l i) + 1) := by
  obtain ⟨a,m⟩ := existsTilt h tu hb k
  rw [optimum tu hb m]
  constructor
  · apply neg_nonneg.mpr
    apply Real.log_nonpos (pos h tu hb k a).le
    refine (m 0).trans ?_
    rw [← norm h,← (product h k).norm]
    simp only [weight,bias,zero_dotProduct,exp_zero,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => (product h k).nn x
  refine ((box h k).startingBound tu (center h k hb) a).trans_eq ?_
  apply sum_congr rfl
  intro i _
  congr 1
  simp [width,mul_sub]

omit h tu hb in
theorem logSublinear {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun k : ℕ => log ((k:ℝ) * w + 1) / k) atTop (𝓝 0) := by
  have l : Tendsto (fun k : ℕ => log k / (k:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have r : Tendsto (fun k : ℕ => log (w+1) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e := l.add r
  rw [zero_add] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
  · filter_upwards with k
    exact div_nonneg (log_nonneg (le_add_of_nonneg_left (by positivity))) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have b : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [← add_div,← log_mul (by linarith : (k:ℝ) ≠ 0) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by linarith)) (by positivity)

theorem limit : Tendsto (fun k : ℕ => D A p l u b k / k) atTop (𝓝 0) := by
  have g (i : Fin n) : 0 ≤ (u i:ℝ) - l i := sub_nonneg.mpr (by exact_mod_cast h.endpoints i)
  have e := tendsto_finsetSum univ fun i _ => logSublinear (g i)
  simp only [sum_const_zero,← sum_div] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun k => div_nonneg (start h tu hb k).1 (by positivity))
    (fun k => div_le_div_of_nonneg_right (start h tu hb k).2 (by positivity))

end Mass.Replicas
