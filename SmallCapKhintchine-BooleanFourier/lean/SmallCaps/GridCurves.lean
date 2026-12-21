import SmallCaps.GridGlobal

/-! The gamma ratio in literal form, a two-point estimate and the
quadratic term in its expansion, including an explicit remainder. -/
noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology
variable {x y q r B : ℝ}

theorem curve_gamma (hq : 0 < q) :
    curve true q = √(1/q) * (Gamma ((1/q)/2) / (√π * Gamma (((1/q)+1)/2))) ∧
    curve false q = c₀^2 / curve true q := by
  have hp : 0 < 1/(2*q) := by positivity
  have hs : exp (log (1/(2*q))/2) = √(1/(2*q)) := by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [← exp_nat_mul,sq_sqrt hp.le]
    rw [Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_log hp]
  have he : c₀*√(1/(2*q))*√π = √(1/q) := by
    have := c_bounds.2.2
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [c₀,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hp.le,sq_sqrt pi_pos.le,
      sq_sqrt (by positivity)]
    field_simp
  constructor
  · simp only [curve,QI.sign,if_true,neg_neg,one_mul,J,if_neg hq.ne',ratioLog,
      exp_sub,exp_add,exp_log (Gamma_pos_of_pos hp),
      exp_log (Gamma_pos_of_pos (show 0 < 1/(2*q)+1/2 by positivity)),hs]
    rw [← he,show 1/q/2=1/(2*q) by ring,show (1/q+1)/2=1/(2*q)+1/2 by ring]
    field_simp
  · have := c_bounds.2.2
    simp [curve,QI.sign,exp_neg]
    field_simp

theorem j_log (hq : 0 < q) : J q ≤ log (1+q)/2 := by
  let x := 1/(2*q)
  have hx : 0 < x := by unfold x; positivity
  have hh := lg_mid (show 0 < x+1/2 by positivity)
  have he : 1+q=(x+1/2)/x := by unfold x;field_simp
  rw [J,if_neg hq.ne',he,log_div (by positivity) hx.ne']
  change ratioLog x ≤ _
  unfold ratioLog at *
  rw [show x+1/2+1/2=x+1 by ring,Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne'] at hh
  linarith only [hh]

theorem log_lower (hx : 0 ≤ x) (h : x ≤ y) (hu : y ≤ B) :
    y-x ≤ (1+B)*(log (1+y)-log (1+x)) := by
  have hy := hx.trans h
  have h₁ := log_le_sub_one_of_pos (show 0 < (1+x)/(1+y) by positivity)
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h₁
  have he : log (1+x) ≤ log (1+y) := log_le_log (by positivity) (by linarith only [h])
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he)]

theorem j_chord (hr : 0 ≤ r) (h : r ≤ q) :
    (q-r)/(4*(1+q^2)) ≤ J q-J r ∧ J q-J r ≤ (q-r)/4 := by
  have hq := hr.trans h
  have ha (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) :
      y-x-(step y-step x) ≤ 4*(1+q^2)*(J y-J x-(J (step y)-J (step x))) := by
    have hy := hx.trans hxy
    have hp := log_lower (mul_nonneg hx (step_nn hx))
      (mul_le_mul hxy (step_mono hx hxy) (step_nn hx) hy)
      (show y*step y ≤ q^2 by
        rw [sq]
        exact mul_le_mul hyq ((step_le hy).trans hyq) (step_nn hy) hq)
    have hd : J y-J x-(J (step y)-J (step x)) =
        (log (1+y*step y)-log (1+x*step x))/2 := by
      linarith only [j_step hx,j_step hy]
    rw [hd]
    linarith only [step_eq hx,step_eq hy,hp]
  have hb (m : ℕ) :
      q-r-(after q m-after r m) ≤ 4*(1+q^2)*(J q-J r-(J (after q m)-J (after r m))) := by
    induction m with
    | zero => simp [after_zero]
    | succ m ih =>
      rw [after_step hr,after_step hq]
      linarith only [ih,ha _ _ (after_nn hr m) (after_mono hr h m) (after_le hq m)]
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm (J q-J r)]
    have ht := ((after_lim hq).sub (after_lim hr)).const_sub (q-r)
    have hu := (((j_lim (after_lim hq) (Eventually.of_forall (after_nn hq))).sub
      (j_lim (after_lim hr) (Eventually.of_forall (after_nn hr)))).const_sub
        (J q-J r)).const_mul (4*(1+q^2))
    simp only [sub_zero] at ht hu
    exact le_of_tendsto_of_tendsto ht hu (Eventually.of_forall hb)
  have hh := (slack_diff hr h).1
  unfold slack at hh
  linarith only [hh]

theorem curve_quadratic (o : Bool) (hq : 0 ≤ q) (hu : q ≤ 1) :
    |curve o q/c₀-(1-QI.sign o*q/4+q^2/32)| ≤ q^3 := by
  have hc := c_bounds.2.2
  have h := j_diff hq (le_refl 0)
  rw [show J 0=0 by simp [J],sub_zero,sub_zero,add_zero,abs_of_nonneg hq] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨hj,hj'⟩ := j_range hq
  have he : |J q^2/2-q^2/32| ≤ q^3/4 := by
    have hs : |J q+q/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h' := mul_le_mul h hs (abs_nonneg _) (by positivity)
    rw [← abs_mul,show (J q-q/4)*(J q+q/4) = 2*(J q^2/2-q^2/32) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h'
    linarith only [h',pow_nonneg hq 3]
  have h₃ : |-QI.sign o*J q| = J q := by
    rw [abs_mul,abs_neg,abs_of_nonneg hj]
    cases o <;> norm_num [QI.sign]
  have hx := Real.exp_bound (h₃.le.trans (by linarith only [hj',hu])) (n:=3) (by decide)
  rw [h₃] at hx
  norm_num [sum_range_succ,Nat.factorial,mul_pow,QI.sign_sq] at hx
  have hy := pow_le_pow_left₀ hj (show J q ≤ q by linarith) 3
  rw [curve,mul_div_cancel_left₀ _ hc.ne']
  obtain ⟨h₄,h₅⟩ := abs_le.mp he
  obtain ⟨h₆,h₇⟩ := abs_le.mp hx
  cases o <;> norm_num [QI.sign] at h₆ h₇ ⊢ <;> rw [abs_le] <;>
    constructor <;> linarith only [h₁,h₂,h₄,h₅,h₆,h₇,hy,pow_nonneg hq 3]

theorem gap_linear {n : ℕ} {d : Vec n} (o : Bool) (hd : normSq d=1)
    (hu : fourth d ≤ 1) : |loss o d - endpointGap o d| ≤ 5*fourth d := by
  have hq := fourth_pos hd
  have hc := c_bounds.2.2
  have h := curve_quadratic o hq.le hu
  have h' := mul_le_mul_of_nonneg_right hu (sq_nonneg (fourth d))
  have he : loss o d - endpointGap o d =
      (-4*QI.sign o*(curve o (fourth d)/c₀ - (1-QI.sign o*fourth d/4))) / fourth d := by
    unfold endpointGap loss normalizedError
    rw [← c₀]
    cases o <;> norm_num [QI.sign] <;> field_simp <;> ring
  rw [he,abs_div,abs_of_pos hq,div_le_iff₀ hq,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<4),show |QI.sign o|=1 by cases o <;> norm_num [QI.sign],
    mul_one]
  rw [abs_le] at h
  rw [mul_comm 4,← le_div_iff₀ (by norm_num : (0:ℝ) < 4),abs_le]
  constructor <;> linarith only [h.1,h.2,h',sq_nonneg (fourth d)]

end SmallCaps.Grid
