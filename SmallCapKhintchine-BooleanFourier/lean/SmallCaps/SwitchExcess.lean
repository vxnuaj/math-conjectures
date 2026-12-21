import SmallCaps.SwitchRootF

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

def third (x : ℝ) := 2*premium x - x*second x

theorem third_deriv (x : ℝ) : HasDerivAt third (-3*second x) x := by
  have h := ((premium_deriv x).const_mul 2).fun_sub
    ((hasDerivAt_id' x).fun_mul (second_deriv x))
  convert h using 1 <;> try rfl
  unfold second
  ring

theorem third_pos (x : ℝ) : 0 < third x := by
  have hm : StrictAnti third := strictAnti_of_deriv_neg fun y => by
    rw [(third_deriv y).deriv]; exact mul_neg_of_neg_of_pos (by norm_num) (second_pos y)
  apply lt_of_le_of_lt _ (hm (lt_add_one x))
  have ht : Tendsto (fun y => -2*φ y) atTop (𝓝 0) := by
    simpa using phi_limit.const_mul (-2)
  apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (x+1),eventually_ge_atTop (0:ℝ)] with y hy hy'
  apply le_trans _ (hm.antitone hy)
  have h := premium_pos hy'
  unfold third second
  linarith only [h,mul_nonneg (sq_nonneg y) h.le,
    show 2*φ y-y*(1-response y) = premium y from rfl]

theorem premium_squeeze (ht : 0 ≤ t) :
    2*φ t/(t^2+3) ≤ premium t ∧ premium t ≤ 2*φ t/(t^2+1) := by
  have hl := third_pos t
  have hu := mul_nonneg ht (second_pos t).le
  unfold third second at *
  have he : 2*φ t-t*(1-response t) = premium t := rfl
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith only [hl,he]),
    (le_div_iff₀ (by positivity)).mpr (by linarith only [hu,he])⟩

theorem gain_squeeze (ho : Odd m) (ht : 0 < t) :
    4*u (m+2)*φ t/(t^2+3) ≤ gain m t ∧ gain m t ≤ R m t/(t^2+1) := by
  rw [gain_sum ho]
  constructor
  · have hh := slice_lower (fun w => premium (t*w)) ho
      (fun w hw => (premium_pos (mul_nonneg ht.le (by linarith))).le)
    rw [mul_one] at hh
    apply le_trans _ hh
    rw [show 4*u (m+2)*φ t/(t^2+3) = 2*u (m+2)*(2*φ t/(t^2+3)) by ring]
    exact mul_le_mul_of_nonneg_left (premium_squeeze ht.le).1
      (mul_nonneg (by norm_num) (u_pos (by omega)).le)
  rw [le_div_iff₀ (by positivity),mul_comm,← E_mul,R,← E_mul]
  apply E_le
  intro x
  have h : 1 ≤ |walk x| := by rw [walk_eq]; exact block_gap (by simpa) _ _
  have he := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow] at he
  have hφ : φ (t*|walk x|) = φ (t*walk x) := by simp [φ,mul_pow]
  rw [← hφ]
  have ht' := mul_nonneg ht.le (abs_nonneg (walk x))
  have hp := premium_pos ht'
  apply le_trans _ ((le_div_iff₀ (by positivity)).mp (premium_squeeze ht').2)
  rw [mul_comm (premium _),mul_pow]
  apply mul_le_mul_of_nonneg_right _ hp.le
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

end SmallCaps.Switch

