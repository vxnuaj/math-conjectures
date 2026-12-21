import SmallCaps.SwitchRootK

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

/-! Central terms and exponentially small lattice remainders. -/
def mesh (t : ℝ) := exp (-4*t^2)

theorem mesh_lt (ht : 0 < t) : mesh t < 1 := exp_lt_one_iff.mpr (by nlinarith)

theorem mesh_pos (t : ℝ) : 0 < mesh t := exp_pos _

theorem grid_decay (t : ℝ) (j : ℕ) : grid t j ≤ φ t*(mesh t)^j := by
  rw [grid,φ,φ,mesh,← exp_nat_mul,div_mul_eq_mul_div,← exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  unfold point
  have ht : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg t)]

theorem mesh_sum (ht : 0 < t) (l : ℕ) : ∑ j ∈ range l, (mesh t)^j ≤ 1/(1-mesh t) := by
  rw [le_div_iff₀ (sub_pos.mpr (mesh_lt ht))]
  have he := geom_sum_mul (mesh t) l
  linarith only [he,pow_nonneg (mesh_pos t).le l]

theorem slice_lower (f : ℝ → ℝ) (ho : Odd m) (hp : ∀ x, 1 ≤ x → 0 ≤ f x) :
    2*u (m+2)*f 1 ≤ E (fun x : Cube m => f |walk x|) := by
  obtain ⟨l,rfl⟩ := ho
  rw [abs_walk,← weight_center l,pow_succ]
  have he : ∀ j ∈ range (l+1), 0 ≤ weight l j*f (point j) := by
    intro j hj
    exact mul_nonneg (weight_pos (Nat.le_of_lt_succ (mem_range.mp hj))).le
      (hp _ (by unfold point; linarith [Nat.cast_nonneg j (α := ℝ)]))
  have hh := single_le_sum he (mem_range.mpr (show 0 < l+1 by omega))
  rw [show point 0 = 1 by simp [point]] at hh
  field_simp
  linarith only [hh]

theorem slice_upper (f : ℝ → ℝ) (ho : Odd m) (ht : 0 < t) (ha : 0 ≤ a)
    (hf : ∀ j, f (point j) ≤ a*(mesh t)^j) :
    E (fun x : Cube m => f |walk x|) ≤ 2*u (m+2)*a/(1-mesh t) := by
  obtain ⟨l,rfl⟩ := ho
  have hm := mesh_pos t
  have hn := sub_pos.mpr (mesh_lt ht)
  have hw := weight_pos (Nat.zero_le l)
  rw [abs_walk,← weight_center l,pow_succ]
  have he : ∀ j ∈ range (l+1), weight l j*f (point j) ≤ weight l 0*a*(mesh t)^j := by
    intro j hj
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (hf j)
      (weight_pos (Nat.le_of_lt_succ (mem_range.mp hj))).le)
    exact mul_le_mul_of_nonneg_right (weight_max _ _) (by positivity)
  have hh := sum_le_sum he
  rw [← mul_sum] at hh
  have hg := hh.trans (mul_le_mul_of_nonneg_left (mesh_sum ht (l+1)) (by positivity))
  field_simp at hg ⊢
  linarith only [hg]

theorem central_R (ho : Odd m) (ht : 0 < t) :
    4*u (m+2)*φ t ≤ R m t ∧ R m t ≤ 4*u (m+2)*φ t/(1-mesh t) := by
  have he : R m t = E (fun x : Cube m => 2*φ (t*|walk x|)) := by
    simp [φ,R,E_mul,mul_pow]
  rw [he]
  constructor
  · have hh := slice_lower (fun w => 2*φ (t*w)) ho (fun _ _ => mul_nonneg
      (by norm_num) (φ_pos _).le)
    rw [mul_one] at hh
    linarith only [hh]
  have hh := slice_upper (fun w => 2*φ (t*w)) ho ht
    (show 0 ≤ 2*φ t by have := φ_pos t; positivity)
    (fun j => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (grid_decay t j) (by norm_num))
  exact hh.trans_eq (by ring)

theorem central_loss (ho : Odd m) (t : ℝ) : 2*u (m+2)*(1-response t) ≤ loss m t := by
  have hh := slice_lower (fun w => w*(1-response (t*w))) ho
    (fun w hw => mul_nonneg (by linarith) (sub_nonneg.mpr (response_lt _).le))
  simp only [mul_one,one_mul,mul_sub,E_sub,walk_mean ho] at hh
  rw [mul_sub,mul_one]
  exact hh

end SmallCaps.Switch

