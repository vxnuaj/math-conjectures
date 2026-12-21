import CorrectMass
noncomputable section
open Finset Matrix Real Filter
open scoped Topology Matrix
namespace Mass.Counting
variable {r n : ℕ}

theorem finiteToSeries (p g : Vec r → ℝ) (pos : ∀ y, 0 ≤ p y)
    (norm : HasSum p 1) (b : Vec r)
    (mean : ∀ j, HasSum (fun y => (y j:ℝ)*p y) (b j:ℝ))
    (ng : ∀ y, 0 < p y → 0 ≤ g y) (C : ℝ)
    (finite : ∀ (T : Finset (Vec r)) (q : Vec r → ℝ),
      (∀ y ∈ T, 0 < p y ∧ 0 < q y) → (∑ y ∈ T, q y) = 1 →
      (∀ j, ∑ y ∈ T, (y j:ℝ)*q y = (b j:ℝ)) → ∑ y ∈ T, g y*q y ≤ C) :
    ∃ v ≤ C, HasSum (fun y => g y*p y) v := by
  let w := fun y : Vec r => ((1:ℝ),liftV y)
  have h : HasSum (fun y => p y • w y) ((1:ℝ),liftV b) := by
    have t : HasSum (fun y => p y • liftV y) (liftV b) := by
      change Tendsto (fun s : Finset (Vec r) => ∑ y ∈ s, p y • liftV y) atTop (𝓝 (liftV b))
      apply tendsto_pi_nhds.mpr
      intro j
      simp only [Finset.sum_apply,Pi.smul_apply,liftV,smul_eq_mul,mul_comm (p _)]
      exact mean j
    simpa only [w,Prod.smul_mk,smul_eq_mul,mul_one] using norm.prodMk t
  have nn (y) : 0 ≤ g y * p y := by
    rcases (pos y).eq_or_lt with z|z
    · rw [← z,mul_zero]
    exact mul_nonneg (ng y z) z.le
  have bound (U : Finset (Vec r)) : ∑ y ∈ U, g y*p y ≤ C := by
    apply le_of_forall_pos_le_add
    intro ε ep
    obtain ⟨S,le,T,q,sup,E,hi⟩ :=
      ((eventually_ge_atTop U).and (correct w p pos h g ep)).exists
    have eq := congrArg Prod.fst E
    simp only [Prod.fst_sum,Prod.smul_fst,smul_eq_mul,w,mul_one] at eq
    have m (j) := congrArg (fun x : ℝ × Param r => x.2 j) E
    simp only [Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,w,liftV,smul_eq_mul,
      mul_comm (q _)] at m
    exact (sum_le_sum_of_subset_of_nonneg le (fun i _ _ => nn i)).trans
      (hi.trans (add_le_add_left (finite T q sup eq m) _))
  have sm := summable_of_sum_le (f := fun y => g y*p y) nn bound
  exact ⟨_,le_of_tendsto sm.hasSum (Eventually.of_forall bound),sm.hasSum⟩

end Mass.Counting
