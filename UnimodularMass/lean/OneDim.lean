import Comparison

noncomputable section
open Finset Real
open scoped Topology
namespace Mass

theorem discreteLaplace (c : ℤ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun k : ℤ => exp (-t*|(k:ℝ)-c|)) ((exp t + 1) / (exp t - 1)) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (by linarith : -t < 0))
  have h' := h.int_rec (h.mul_right (exp (-t)))
  rw [show (1-exp (-t))⁻¹ + (1-exp (-t))⁻¹ * exp (-t) = (exp t + 1)/(exp t - 1) by
    rw [exp_neg]
    have hp : 1 < exp t := one_lt_exp_iff.mpr ht
    have hn : exp t - 1 ≠ 0 := by linarith
    have he := (exp_pos t).ne'
    field_simp
    ] at h'
  apply (Equiv.addRight c).hasSum_iff.mp
  convert h' using 1
  funext k
  cases k with
  | ofNat n =>
    simp [mul_comm (-t)]
    rw [← mul_neg,exp_nat_mul]
  | negSucc n =>
    simp only [Function.comp_apply, Equiv.coe_addRight, Int.negSucc_eq, Int.cast_add,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, add_sub_cancel_right, abs_neg,
      abs_of_nonneg (show (0:ℝ) ≤ n + 1 by positivity)]
    rw [mul_comm,add_mul,one_mul,exp_add,exp_nat_mul]

theorem cothUpper {t : ℝ} (ht : 0 < t) :
    (exp t + 1) / (exp t - 1) ≤ 2/t + t/6 := by
  have h := sum_le_exp_of_nonneg ht.le 6
  norm_num [sum_range_succ, Nat.factorial] at h
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ t^2-6*t+12 by nlinarith [sq_nonneg (t-3)])
  have q : 0 ≤ t^5*(t^2-t+2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (t-1)])
  have hp : 1 < exp t := one_lt_exp_iff.mpr ht
  rw [div_le_iff₀ (by linarith : 0 < exp t - 1)]
  field_simp
  linarith

theorem Law.centerPos (p : Law) {c : ℤ} (e : p.mean = c) : 0 < p.p c := by
  obtain ⟨⟨l,hl,a⟩,⟨u,hu,b⟩⟩ := brackets p
  rw [e] at a b
  exact p.interval l c u (by exact_mod_cast a) (by exact_mod_cast b) hl hu

theorem Law.supporting (p : Law) {c : ℤ} (e : p.mean = c) :
    ∃ s : ℝ, ∀ k : ℤ, p.p k ≤ p.p c * exp (((k:ℝ)-c)*s) := by
  have hc := p.centerPos e
  by_cases h : 0 < p.p (c+1)
  · refine ⟨log (p.p (c+1))-log (p.p c), ?_⟩
    intro k
    rcases (p.nonneg k).eq_or_lt with z|pos
    · rw [← z]; positivity
    have lo : 0 < p.p (min c k) := by rcases min_choice c k with a|a <;> rwa [a]
    have hi : 0 < p.p (max (c+1) k) := by rcases max_choice (c+1) k with a|a <;> rwa [a]
    have site : Site p.p (min c k) (max (c+1) k) :=
      ⟨fun j hj hu => p.interval _ _ _ hj hu lo hi, fun j _ _ => p.lc j⟩
    have b := site.secant (k := c) (i := k) (by omega) (by omega) (by omega) (by omega)
    apply (log_le_log_iff pos (mul_pos hc (exp_pos _))).mp
    rw [log_mul hc.ne' (exp_pos _).ne', log_exp]
    exact b
  · have l (k : ℤ) (hk : 0 < p.p k) : k ≤ c := by
      by_contra! a
      exact h (p.interval c _ k (by omega) (by omega) hc hk)
    have z := (Trunc.centered p).neg
    have nn : ∀ k, 0 ≤ -Trunc.m1 p k := by
      intro k
      unfold Trunc.m1 Trunc.x
      rw [e]
      rcases (p.nonneg k).eq_or_lt with r|r
      · simp [← r]
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by exact_mod_cast l k r)) r.le)
    refine ⟨0,fun k => ?_⟩
    simp only [mul_zero,exp_zero,mul_one]
    rcases (p.nonneg k).eq_or_lt with r|r
    · exact r.ge.trans hc.le
    rcases (l k r).eq_or_lt with rfl|lt
    · exact le_rfl
    have a : 0 < -Trunc.m1 p k := by
      unfold Trunc.m1 Trunc.x
      rw [e]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast lt)) r)
    have b := z.summable.tsum_pos nn k a
    rw [z.tsum_eq,neg_zero] at b
    exact (lt_irrefl _ b).elim

theorem laplaceBound (p : Law) {c : ℤ} (e : p.mean = c) {t : ℝ} (ht : 0 < t) :
    3/2 - t^2/2 * p.variance ≤ p.p c * exp 1 * (2/t + t/6) := by
  obtain ⟨s,hs⟩ := p.supporting e
  have a := (((p.prob.mul_left (3/2)).sub ((Trunc.varianceSum p).mul_left (t^2/2))).sub
    ((Trunc.centered p).mul_left s))
  rw [mul_one,mul_zero,sub_zero] at a
  have b := (discreteLaplace c t ht).mul_left (p.p c * exp 1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cothUpper ht)
    (mul_nonneg (p.nonneg _) (exp_pos _).le))
  rw [← a.tsum_eq, ← b.tsum_eq]
  apply a.summable.tsum_le_tsum _ b.summable
  intro k
  unfold Trunc.m1 Trunc.m2 Trunc.x
  rw [e]
  let y := (k:ℝ)-c
  have d : 3/2-t^2/2*y^2-s*y ≤ exp (1-t*|y|-y*s) := by
    have q := sq_nonneg (t*|y|-1)
    rw [sub_sq, mul_pow, sq_abs] at q
    linarith [add_one_le_exp (1-t*|y|-y*s)]
  have u := mul_le_mul_of_nonneg_right (hs k) (exp_pos (1-t*|y|-y*s)).le
  change p.p k * _ ≤ p.p c * exp (y*s) * _ at u
  rw [mul_assoc, ← exp_add, show y*s+(1-t*|y|-y*s) = 1 + -t*|y| by ring, exp_add,
    ← mul_assoc] at u
  apply le_trans _ u
  change _ ≤ p.p k * exp (1-t*|y|-y*s)
  apply le_trans _ (mul_le_mul_of_nonneg_left d (p.nonneg k))
  apply le_of_eq
  unfold y
  ring

theorem chebyshev (p : Law) {c : ℤ} (e : p.mean = c) :
    1-p.p c ≤ p.variance := by
  have f : HasSum (fun i : ℤ => if i = c then p.p c else 0) (p.p c) := by
    simpa using hasSum_single (f := fun i : ℤ => if i = c then p.p c else 0) c
      (fun j hj => if_neg hj)
  have a := p.prob.sub f
  have b := Trunc.varianceSum p
  rw [← a.tsum_eq, ← b.tsum_eq]
  apply a.summable.tsum_le_tsum _ b.summable
  intro i
  unfold Trunc.m2 Trunc.x
  rw [e]
  by_cases hi : i = c
  · simp [hi]
  · rw [if_neg hi, sub_zero]
    have d : 1 ≤ |(i:ℝ)-c| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    exact le_mul_of_one_le_left (p.nonneg i) (by nlinarith [sq_abs ((i:ℝ)-c)])

theorem Law.vnn (p : Law) : 0 ≤ p.variance :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (p.nonneg _)

theorem univariateLower (p : Law) {c : ℤ} (e : p.mean = c) :
    1 ≤ p.p c * √(p.variance+1/12) * √(4*π*exp 1) := by
  have hv := p.vnn
  have hp := p.centerPos e
  have hi : 32 ≤ 4*π*exp 1 := by
    nlinarith [pi_gt_three, exp_one_gt_d9, mul_pos
      (sub_pos.mpr pi_gt_three) (sub_pos.mpr exp_one_gt_d9)]
  rcases le_total p.variance (3/5) with h|h
  · apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), one_pow]
    have q : 1-p.variance ≤ p.p c := by linarith [chebyshev p e]
    have g : 1/32 ≤ (1-p.variance)^2 * (p.variance+1/12) := by
      nlinarith [mul_nonneg hv (sq_nonneg (p.variance - 1)),
        mul_nonneg (show 0 ≤ 3/5-p.variance by linarith) (sq_nonneg p.variance),
        mul_nonneg hv (show 0 ≤ 3/5-p.variance by linarith)]
    calc
      (1:ℝ) = (1/32)*32 := by norm_num
      _ ≤ _ := mul_le_mul (g.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by linarith) q 2) (by positivity))) hi (by norm_num) (by positivity)
  · have v : 0 < p.variance := by linarith
    have sv := sqrt_pos.mpr v
    let t := (√p.variance)⁻¹
    have ht : 0 < t := by unfold t; positivity
    have tv : t^2 * p.variance = 1 := by
      unfold t
      rw [inv_pow, sq_sqrt hv, inv_mul_cancel₀ v.ne']
    have a := laplaceBound p e ht
    have b : 1 ≤ p.p c * exp 1 * (2/t + t/6) := by linarith
    have key : exp 1 * (2/t + t/6) ≤ √(p.variance+1/12) * √(4*π*exp 1) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      have id : 2/t + t/6 = 2*(p.variance+1/12)/√p.variance := by
        unfold t
        field_simp
        nlinarith [sq_sqrt hv]
      rw [id, div_pow, sq_sqrt hv, ← mul_div_assoc, div_le_iff₀ v]
      have cmp : exp 1 * (p.variance + 1/12) ≤ π * p.variance := by
        nlinarith [mul_le_mul_of_nonneg_right pi_gt_d2.le hv,
          mul_le_mul_of_nonneg_right exp_one_lt_d9.le hv, exp_one_lt_d9]
      have d := mul_le_mul_of_nonneg_left cmp
        (show 0 ≤ 4 * exp 1 * (p.variance+1/12) by positivity)
      linarith
    rw [mul_assoc] at b ⊢
    exact b.trans (mul_le_mul_of_nonneg_left key hp.le)

theorem univariateUpper (p : Law) (k : ℤ) :
    p.p k * √(p.variance+1/12) ≤ 1 := by
  have a := atomVariance p k
  have v := p.vnn
  have q := p.nonneg k
  have h : p.p k ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (p.p k)) v]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, sq_sqrt (by positivity)]
  nlinarith

variable {n : ℕ}

theorem identityMass (p : Fin n → Law) (y : Vec n) : mass (1 : Mat n n) p y = joint p y := by
  simp [mass, joint]

theorem liftOne : liftA (1 : Mat n n) = 1 := by
  ext i j
  simp [liftA,Matrix.one_apply]

theorem identityDet (p : Fin n → Law) :
    √(S (1 : Mat n n) p).det = ∏ i, √((p i).variance+1/12) := by
  rw [S, liftOne,Matrix.transpose_one,one_mul,mul_one,Matrix.diagonal_add,
    Matrix.det_diagonal,sqrt_prod]
  exact fun i _ => add_nonneg (p i).vnn (by norm_num)

/-- Product estimate with no row dependence between the coordinates. -/
theorem identityBounds (p : Fin n → Law) :
    (∀ y, mass (1 : Mat n n) p y ≤ 1 / √(S (1 : Mat n n) p).det) ∧
    (∀ b, Central (1 : Mat n n) p b →
      1 / (√(4*π*exp 1))^n / √(S (1 : Mat n n) p).det ≤ mass (1 : Mat n n) p b) := by
  have h := sqrt_pos.mpr (detPositive (1 : Mat n n) p)
  constructor
  · intro y
    rw [le_div_iff₀ h, identityDet, identityMass,joint,←prod_mul_distrib]
    exact prod_le_one (fun i _ => mul_nonneg ((p i).nonneg _) (sqrt_nonneg _))
      (fun i _ => univariateUpper (p i) _)
  · intro b hb
    rw [Central,liftOne,Matrix.one_mulVec] at hb
    rw [div_le_iff₀ h, div_le_iff₀ (by positivity),identityMass,identityDet,joint,
      ← prod_mul_distrib, show (√(4*π*exp 1))^n = ∏ _ : Fin n, √(4*π*exp 1) by simp]
    rw [← prod_mul_distrib]
    exact one_le_prod (fun i _ => univariateLower (p i) (congrFun hb i))

end Mass
