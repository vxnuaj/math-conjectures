import SmallCaps.PairIntegral

noncomputable section
namespace SmallCaps
open Real Filter Topology MeasureTheory Finset
variable {n k : ℕ} {a : Vec n}

theorem E_sub (f g : Cube n → ℝ) :
    E (fun x => f x - g x) = E f - E g := by simp [E,sum_sub_distrib,sub_div]

theorem interval_E {l r : ℝ} (f : Cube n → ℝ → ℝ)
    (hf : ∀ x, IntervalIntegrable (f x) volume l r) :
    (∫ t in l..r, E fun x => f x t) = E (fun x => ∫ t in l..r, f x t) := by
  unfold E
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (fun x _ => hf x)]

theorem intervalIntegrable_E {l r : ℝ} (f : Cube n → ℝ → ℝ)
    (hf : ∀ x, IntervalIntegrable (f x) volume l r) :
    IntervalIntegrable (fun t => E fun x => f x t) volume l r := by
  unfold E
  apply IntervalIntegrable.div_const
  simp_rw [← Finset.sum_apply (g := f)]
  exact IntervalIntegrable.sum univ (fun x _ => hf x)

def cubeCosD (a : Vec n) (t : ℝ) := E fun x => -lin a x * sin (lin a x * t)

theorem cubeCosD_zero (a : Vec n) : cubeCosD a 0 = 0 := by simp [cubeCosD,E]

theorem cubeCos_deriv (a : Vec n) (t : ℝ) : HasDerivAt (cubeCos a) (cubeCosD a t) t := by
  unfold cubeCos cubeCosD E
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum (A := fun x t => cos (lin a x * t))
  intro x _
  convert ((hasDerivAt_id' t).const_mul (lin a x)).cos using 1 <;> try rfl
  ring

theorem cubeCos_cont (a : Vec n) : Continuous (cubeCos a) :=
  continuous_iff_continuousAt.mpr fun t => (cubeCos_deriv a t).continuousAt

theorem cubeCosD_cont (a : Vec n) : Continuous (cubeCosD a) := by
  unfold cubeCosD E
  fun_prop

theorem cubeCos_wave (a : Vec n) (t : ℝ) :
    pairWeight t * cubeCosD a t = E (fun x => -lin a x * sineWave (lin a x) t) := by
  rw [cubeCosD,← E_mul]
  congr 1
  funext x
  unfold pairWeight sineWave
  ring

theorem cubeCos_wave_integrable (a : Vec n) :
    IntervalIntegrable (fun t => pairWeight t * cubeCosD a t) volume 0 π := by
  simp_rw [cubeCos_wave]
  exact intervalIntegrable_E _ fun _ => (sineWave_integrable _).const_mul _

def majorMean (a : Vec n) := E fun x => oddMajor (lin a x)

theorem majorMean_eq (a : Vec n) :
    majorMean a = 2/π^2*(1+cubeCos a π - ∫ t in (0:ℝ)..π, pairWeight t * cubeCosD a t) := by
  simp_rw [cubeCos_wave]
  rw [interval_E (fun x t => -lin a x * sineWave (lin a x) t)
    (fun _ => (sineWave_integrable _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [cubeCos,← E_const n 1,← E_add,← E_sub,← E_mul]
  unfold majorMean
  congr 1
  funext x
  rw [oddMajor,sineIntegral,mul_comm π]
  ring

theorem oddMajor_walk (ho : Odd k) (x : Cube k) : oddMajor (walk x) = |walk x| := by
  rw [walk_eq]
  obtain ⟨l,hl⟩ := block_parity univ (fun _ => 1) x
  obtain ⟨r,rfl⟩ := ho
  rw [hl,card_univ,Fintype.card_fin]
  rcases le_or_gt l r with h|h
  · have he : 2*(l:ℝ) - ((2*r+1 : ℕ):ℝ) = -(1 + 2*((r-l:ℕ):ℝ)) := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    rw [he,oddMajor_neg,oddMajor_contact,abs_neg,abs_of_nonneg (by positivity)]
  have he : 2*(l:ℝ) - ((2*r+1 : ℕ):ℝ) = 1 + 2*((l-(r+1):ℕ):ℝ) := by
    rw [Nat.cast_sub h]
    push_cast
    ring
  rw [he,oddMajor_contact,abs_of_nonneg (by positivity)]

theorem majorMean_walk (ho : Odd k) : majorMean (fun _ : Fin k => 1) = k*u k := by
  rw [← walk_mean ho]
  unfold majorMean
  congr 1
  funext x
  simpa [lin,walk] using oddMajor_walk ho x


theorem majorMean_compare (ha : cap a 1) (ho : Odd k) (hk : normSq a ≤ k) :
    majorMean a ≤ k*u k - ((k:ℝ) - normSq a)/2 * u (k+2) := by
  let b := ((k:ℝ) - normSq a)/2
  let v (m : ℕ) : Vec m := fun _ => 1
  let F := fun t => cubeCos a t - cubeCos (v k) t -
    b * (cubeCos (v k) t - cubeCos (v (k+2)) t)
  let D := fun t => cubeCosD a t - cubeCosD (v k) t -
    b * (cubeCosD (v k) t - cubeCosD (v (k+2)) t)
  have hd (t : ℝ) : HasDerivAt F (D t) t :=
    ((cubeCos_deriv a t).fun_sub (cubeCos_deriv _ t)).fun_sub
      (((cubeCos_deriv _ t).fun_sub (cubeCos_deriv _ t)).const_mul b)
  have hc : Continuous D :=
    ((cubeCosD_cont _).sub (cubeCosD_cont _)).sub
      (continuous_const.mul ((cubeCosD_cont _).sub (cubeCosD_cont _)))
  have he (t : ℝ) : pairWeight t * D t =
      (pairWeight t * cubeCosD a t - pairWeight t * cubeCosD (v k) t) -
      b * (pairWeight t * cubeCosD (v k) t - pairWeight t * cubeCosD (v (k+2)) t) := by
    unfold D
    ring
  have ia := cubeCos_wave_integrable a
  have ib := cubeCos_wave_integrable (v k)
  have ic := cubeCos_wave_integrable (v (k+2))
  have hi : IntervalIntegrable (fun t => pairWeight t * D t) volume 0 π := by
    simp_rw [he]
    exact (ia.sub ib).sub ((ib.sub ic).const_mul b)
  have h₁ : ∀ t ∈ Set.Ioo 0 (π/2), 0 ≤ F t := by
    intro t ht
    simp only [F,v,cubeCos_ones,b]
    linarith only [cubeCos_low ha hk ht.1.le ht.2]
  have ho' := ho.add_even (show Even 2 by decide)
  have h₂ : ∀ t ∈ Set.Ioo 0 (π/2), 0 ≤ F t + F (π-t) := by
    intro t ht
    simp only [F,v,cubeCos_ones,cos_pi_sub,ho.neg_pow,ho'.neg_pow]
    linarith only [cubeCos_pair ha ht.1.le ht.2.le]
  have h := paired_integral hd hc (by simp [F,cubeCos_zero])
    (by simp [D,cubeCosD_zero]) hi h₁ h₂
  simp_rw [he] at h
  rw [intervalIntegral.integral_sub (ia.sub ib) ((ib.sub ic).const_mul b),
    intervalIntegral.integral_sub ia ib,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ib ic] at h
  have hj : majorMean a ≤ majorMean (v k) +
      b * (majorMean (v k) - majorMean (v (k+2))) := by
    rw [majorMean_eq,majorMean_eq,majorMean_eq]
    unfold F at h
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2/π^2 by positivity)]
  unfold v at hj
  rw [majorMean_walk ho,majorMean_walk ho'] at hj
  push_cast at hj
  change majorMean a ≤ k * u k - b * u (k+2)
  linarith only [hj,congrArg (b * ·) (u_step ho)]

end SmallCaps

