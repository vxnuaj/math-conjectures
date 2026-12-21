import SmallCaps.SwitchWeights

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def potential (t : ℝ) (l j : ℕ) := 4*t*flow l j*∑ i ∈ range j, grid t i

theorem potential_step (hj : j ≤ l) (t : ℝ) :
    weight l j * (point j*response (t*point j) - (2*l+1:ℝ)*t*2*grid t j) =
      weight l j * point j * gridGap t j - (potential t l (j+1)-potential t l j) := by
  unfold potential gridGap
  rw [flow_next hj, sum_range_succ]
  unfold flow point
  ring

theorem positive_sum (ht : 0 < t) (l : ℕ) :
    0 < ∑ j ∈ range (l+1),
      weight l j * (point j*response (t*point j) - (2*l+1:ℝ)*t*2*grid t j) := by
  have hh : ∀ j ∈ range (l+1), j ≤ l := fun _ hj => Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_congr rfl (fun j hj => potential_step (hh j hj) t),
    sum_sub_distrib,sum_range_sub (potential t l),show potential t l 0 = 0 by simp [potential],
    show potential t l (l+1) = 0 by simp [potential,flow_next (le_refl l)],sub_zero,sub_zero]
  exact sum_pos (fun j hj => mul_pos (mul_pos (weight_pos (hh j hj)) (point_pos j))
    (gridGap_pos ht j)) (nonempty_range_iff.mpr (by omega))

/-- Strict positivity of the common radial derivative at every positive
slope, for every odd walk. -/
theorem corr_strict (ho : Odd m) (ht : 0 < t) : m*t*R m t < corr m t := by
  obtain ⟨l,rfl⟩ := ho
  let f := fun x : ℝ => x*response (t*x)-(2*l+1:ℝ)*t*2*φ (t*x)
  have hf : 0 < E (fun x : Cube (2*l+1) => f |walk x|) := by
    rw [abs_walk l f]
    exact div_pos (positive_sum ht l) (by positivity)
  have he : ∀ x : ℝ, φ (t*|x|) = φ (t*x) := by intro x; simp [φ,mul_pow]
  simp only [f,he,E_sub,E_mul] at hf
  unfold R corr
  push_cast
  linarith only [hf]

theorem speed_pos (ho : Odd m) (t : ℝ) : 0 < speed m t := by
  unfold speed E
  apply div_pos _ (by positivity)
  apply sum_pos _ univ_nonempty
  intro x _
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (abs_pos.mp (walk_pos ho x)))) (φ_pos _)

end SmallCaps.Switch

