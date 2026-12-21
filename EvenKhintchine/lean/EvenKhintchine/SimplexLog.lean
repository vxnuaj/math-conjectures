import EvenKhintchine.SimplexPhase

/-! Endpoint of the simplex problem. Real.log x equals log |x|, with log 0 = 0. -/
noncomputable section
namespace EK.Simplex
open Real Set Finset Filter Topology Cube
variable {n : ℕ} {x y u v A : ℝ} {a : Fin n → ℝ}

def weight (x : ℝ) := x^2*log x
def score (a : Fin n → ℝ) := ∑ i, weight (a i)
def LogOpt (a : Fin n → ℝ) := Feasible a ∧ ∀ b : Fin n → ℝ, Feasible b → score b ≤ score a

theorem weight_deriv (x : ℝ) : HasDerivAt weight (2*x*log x+x) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun x : ℝ => x * log x) (𝓝 (0:ℝ)) (𝓝 (0 * log 0)) := continuous_mul_log.continuousAt
    simp only [zero_add,weight,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,
      sub_zero,smul_eq_mul,add_zero] at h ⊢
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    field_simp
  convert! ((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).log hx) using 1
  norm_num;field_simp

theorem log_optimum (hn : 2 ≤ n) : ∃ a : Fin n → ℝ, LogOpt a := by
  have hc : Continuous (score (n:=n)) := by
    have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
    unfold score
    fun_prop
  obtain ⟨i,j,hij⟩ := two_indices hn
  obtain ⟨a,ha,h⟩ := compact_feasible.exists_isMaxOn ⟨_,feasible_pair hij⟩ hc.continuousOn
  exact ⟨a,ha,fun _ hh => h hh⟩

theorem score_neg (a : Fin n → ℝ) : score (-a) = score a := by simp [score,weight]

theorem LogOpt.neg (ha : LogOpt a) : LogOpt (-a) :=
  ⟨ha.1.neg,fun b hb => by rw [score_neg];exact ha.2 b hb⟩

theorem score_scaled (b : Fin n → ℝ) (hb : 0 < energy b) :
    score (fun i => b i / √(energy b)) = score b / energy b - log (energy b) / 2 := by
  have h (x : ℝ) : weight (x/√(energy b)) =
      weight x / energy b - x^2 * (log (energy b)/2) / energy b := by
    by_cases hx : x=0
    · simp [weight,hx]
    rw [weight,weight,div_pow,sq_sqrt hb.le,log_div hx (by positivity),log_sqrt hb.le]
    ring
  simp only [score,h,sum_sub_distrib,← sum_div,← sum_mul]
  change _ - energy b * _ / energy b = _
  rw [mul_div_cancel_left₀ _ hb.ne']

theorem LogOpt.bound (ha : LogOpt a) (b : Fin n → ℝ) (hb : ∑ i, b i = 0) :
    score b ≤ score a * energy b + energy b * log (energy b)/2 := by
  rcases eq_or_lt_of_le (energy_nn b) with hz|hz
  · have h (i) : b i = 0 := sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (b i))).mp hz.symm i (mem_univ _))
    simp [← hz,score,weight,h]
  have hf : Feasible (fun i => b i / √(energy b)) := by
    constructor
    · rw [← sum_div,hb,zero_div]
    · rw [energy]
      simp only [div_pow,← sum_div,sq_sqrt hz.le]
      exact div_self hz.ne'
  have h := ha.2 _ hf
  rw [score_scaled b hz,sub_le_iff_le_add,div_le_iff₀ hz] at h
  linarith only [h]

def logH (A x : ℝ) := x*log x - A*x
def inner (A x : ℝ) := x = 0 ∨ log x + 1 ≤ A

def logPerturb (A u v t : ℝ) :=
  weight (u+t) + weight (v-t) - A*normPath u v t -
    (normPath u v t * log (normPath u v t))/2

theorem LogOpt.perturb (ha : LogOpt a) {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    logPerturb (score a) (a i) (a j) t ≤ logPerturb (score a) (a i) (a j) 0 := by
  have h1 : ∑ k, slots a i j t (-t) k = 0 := by
    rw [slots_sum _ _ _ _ _ (fun x => x) hij,ha.1.1];ring
  have h2 : energy (slots a i j t (-t)) = normPath (a i) (a j) t := by
    rw [energy,slots_sum _ _ _ _ _ (fun x => x^2) hij]
    unfold normPath
    linarith only [show ∑ i,a i^2=1 from ha.1.2]
  have h3 := ha.bound _ h1
  rw [h2,score,slots_sum _ _ _ _ _ weight hij,← sub_eq_add_neg] at h3
  rw [logPerturb,logPerturb,show normPath (a i) (a j) 0 = 1 by simp [normPath],
    log_one,mul_one,add_zero,sub_zero]
  unfold score at *
  linarith only [h3]

theorem LogOpt.stationary (ha : LogOpt a) (i j : Fin n) :
    logH (score a) (a i) = logH (score a) (a j) := by
  by_cases hij : i = j
  · rw [hij]
  have hm : IsLocalMax (logPerturb (score a) (a i) (a j)) 0 :=
    Eventually.of_forall (ha.perturb hij)
  have hu := (weight_deriv (a i+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (a i))
  have hv := (weight_deriv (a j-0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (a j))
  have hd := normPath_deriv (a i) (a j) 0
  have hh := ((hasDerivAt_mul_log (by simp [normPath] : normPath (a i) (a j) 0 ≠ 0)).comp 0 hd).div_const 2
  have he := hm.hasDerivAt_eq_zero (((hu.add hv).sub (hd.const_mul (score a))).sub hh)
  simp [normPath] at he
  unfold logH
  linarith only [he]

end EK.Simplex
