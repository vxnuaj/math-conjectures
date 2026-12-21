import SmallCaps.SwitchBound

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

/-! Parameterization by the signal-to-noise ratio t. -/
def den (m : ℕ) (t : ℝ) := √(1+m*t^2)
def beta (m : ℕ) (t : ℝ) := t/den m t
def level (m : ℕ) (t : ℝ) := corr m t/m
def Kval (m : ℕ) (t : ℝ) := (t*corr m t+R m t)/den m t
def Fval (m : ℕ) (t : ℝ) := J m (level m t) t
def loss (m : ℕ) (t : ℝ) := m*u m - corr m t

theorem den_pos (m : ℕ) (t : ℝ) : 0 < den m t := by unfold den; positivity

theorem den_sq (m : ℕ) (t : ℝ) : den m t ^ 2 = 1+m*t^2 := sq_sqrt (by positivity)

theorem den_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (den m) (m*t/den m t) t := by
  have hh := ((((hasDerivAt_id' t).fun_pow 2).const_mul (m:ℝ)).const_add 1).sqrt
    (by positivity)
  convert hh using 1 <;> try rfl
  unfold den
  have : 0 < √(1+(m:ℝ)*t^2) := by positivity
  field_simp
  ring

theorem beta_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (beta m) (1/den m t^3) t := by
  have hp := den_pos m t
  have hh := (hasDerivAt_id' t).div (den_deriv m t) hp.ne'
  convert hh using 1 <;> try rfl
  field_simp
  linarith only [den_sq m t]

theorem beta_mono (m : ℕ) : StrictMono (beta m) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(beta_deriv m t).deriv]
  have := den_pos m t
  positivity

theorem level_mono (ho : Odd m) : StrictMono (level m) := by
  intro x y h
  have := ho.pos
  exact div_lt_div_of_pos_right (corr_increasing ho h) (by positivity)

theorem Kval_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (Kval m) ((corr m t-m*t*R m t)/den m t^3) t := by
  have hp := den_pos m t
  have hh := (((hasDerivAt_id' t).fun_mul (corr_deriv m t)).fun_add (R_deriv m t)).div
    (den_deriv m t) hp.ne'
  convert hh using 1 <;> try rfl
  field_simp
  linarith only [congrArg (fun d => d * corr m t) (den_sq m t)]

theorem Fval_eq (ho : Odd m) (t : ℝ) :
    Fval m t = corr m t ^2/m + R m t^2 := by
  have h := ho.pos
  unfold Fval J level
  field_simp

theorem Fval_deriv (ho : Odd m) (t : ℝ) :
    HasDerivAt (Fval m) (2*(corr m t-m*t*R m t)*speed m t/m) t := by
  have h := ho.pos
  have hh := ((((corr_deriv m t).fun_pow 2).div_const (m:ℝ))).fun_add
    ((R_deriv m t).fun_pow 2)
  rw [show Fval m = _ from funext (Fval_eq ho)]
  convert hh using 1 <;> try rfl
  field_simp
  ring

theorem Kval_mono (ho : Odd m) : StrictMonoOn (Kval m) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun t => (Kval_deriv m t).continuousAt).continuousOn
  intro t ht
  rw [interior_Ici] at ht
  rw [(Kval_deriv m t).deriv]
  exact div_pos (sub_pos.mpr (corr_strict ho ht)) (pow_pos (den_pos m t) _)

theorem Fval_mono (ho : Odd m) : StrictMonoOn (Fval m) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun t => (Fval_deriv ho t).continuousAt).continuousOn
  intro t ht
  rw [interior_Ici] at ht
  rw [(Fval_deriv ho t).deriv]
  have := ho.pos
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr (corr_strict ho ht)))
    (speed_pos ho _)) (by positivity)

theorem loss_pos (ho : Odd m) (t : ℝ) : 0 < loss m t := by
  have hu := (corr_increasing ho).monotone.ge_of_tendsto (corr_limit ho) (t+1)
  exact sub_pos.mpr ((corr_increasing ho (lt_add_one t)).trans_le hu)

theorem response_bound (ho : Odd m) (t : ℝ) :
    R m t ^ 2 < 2*u (m+2)*loss m t := by
  have hu := u_pos (show 0 < m+2 by omega)
  have hr := R_positive m t
  let x := u (m+2)/R m t
  have hp : 0 < x := div_pos hu hr
  have he := gain_bound ho hp
  have hg := gaussian_support ho zero_lt_one x t
  rw [div_one,one_mul,one_mul] at hg
  have hh : gain m x < R m t/2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*x by positivity)
    exact he.trans_eq (by unfold x; field_simp)
  unfold gain x at hh
  unfold x at hg
  have ht : R m t/2 < u (m+2)/R m t * loss m t := by
    unfold loss
    linarith only [hh,hg]
  field_simp at ht
  linarith only [ht]

end SmallCaps.Switch

