import SmallCaps.CentralWindow

noncomputable section
namespace SmallCaps
open Real MeasureTheory Finset
variable {n k : ℕ} {a : Vec n} {B δ t : ℝ}

theorem cos_gauss_upper (ht : |t| ≤ π) : cos t ≤ exp (-(t^2/2)) := by
  let F := fun x => cos x * exp (x^2/2)
  have hd (x : ℝ) : HasDerivAt F ((x*cos x-sin x)*exp (x^2/2)) x := by
    have h := (((hasDerivAt_id' x).fun_pow 2).div_const 2).exp
    convert (hasDerivAt_cos x).fun_mul h using 1 <;> try rfl
    norm_num
    ring
  have hm : AntitoneOn F (Set.Icc 0 π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(hd x).deriv]
    have h := interior_subset hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_cos_le_sin h.1 h.2)) (exp_pos _).le
  have h := hm (Set.left_mem_Icc.mpr pi_pos.le) ⟨abs_nonneg _,ht⟩ (abs_nonneg t)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  simpa [F,sq_abs] using h

theorem exp_lower_three_halves : 1/5 ≤ exp (-(3/2)) := by
  have h₁ : 29/32 ≤ exp (-(3/32)) := by linarith only [add_one_le_exp (-(3/32))]
  rw [show (-(3/2):ℝ) = ((16:ℕ):ℝ) * (-(3/32)) by norm_num,exp_nat_mul]
  exact le_trans (by norm_num : (1:ℝ)/5 ≤ (29/32)^16) (pow_le_pow_left₀ (by norm_num) h₁ 16)

theorem cos_gauss_lower (ht : |t| ≤ 11*π/20) :
    -cos t ≤ (4/5)*exp (-(t^2/2)) := by
  have he : 1/5 ≤ exp (-(t^2/2)) := by
    apply exp_lower_three_halves.trans (exp_le_exp.mpr _)
    have h : |t| ≤ 11*3.1416/20 := by linarith only [ht,pi_lt_d4]
    linarith only [pow_le_pow_left₀ (abs_nonneg t) h 2,sq_abs t]
  have h₁ : cos (11*π/20) ≤ cos t := by
    rw [← cos_abs t]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [pi_pos]) ht
  rw [show 11*π/20 = π/20 + π/2 by ring,cos_add,cos_pi_div_two,sin_pi_div_two] at h₁
  linarith only [he,h₁,sin_le (show 0 ≤ π/20 by positivity),pi_lt_d2]

theorem cos_gauss_abs (ht : |t| ≤ 11*π/20) : |cos t| ≤ exp (-(t^2/2)) := by
  rw [abs_le]
  exact ⟨by linarith only [cos_gauss_lower ht,exp_pos (-(t^2/2))],
    cos_gauss_upper (by linarith [pi_pos])⟩

theorem phase_prod_upper (e : Vec n) (he : ∀ i, |e i| ≤ 11*π/20) :
    (∏ i, cos (e i)) ≤ exp (-(normSq e / 2)) := by
  rw [normSq,Finset.sum_div,← sum_neg_distrib,exp_sum]
  apply le_trans (le_abs_self _)
  rw [abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => cos_gauss_abs (he i))

theorem phase_prod_lower (e : Vec n) (he : ∀ i, |e i| ≤ 11*π/20) :
    -(∏ i, cos (e i)) ≤ (4/5)*exp (-(normSq e / 2)) := by
  by_cases h : ∀ i, 0 ≤ cos (e i)
  · exact (neg_nonpos.mpr (prod_nonneg (fun i _ => h i))).trans (by positivity)
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [normSq,Finset.sum_div,← sum_neg_distrib,exp_sum]
  apply le_trans (neg_le_abs _)
  rw [abs_prod,← mul_prod_erase _ _ (mem_univ i),abs_of_neg hi,
    ← mul_prod_erase univ (fun j => exp (-(e j^2/2))) (mem_univ i),← mul_assoc]
  exact mul_le_mul (cos_gauss_lower (he i)) (prod_le_prod
    (fun _ _ => abs_nonneg _) (fun j _ => cos_gauss_abs (he j)))
    (prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)


def phaseSet (a : Vec n) := univ.filter fun i => (1/2:ℝ) ≤ |a i|

def phaseError (a : Vec n) (t : ℝ) : Vec n :=
  fun i => |a i| * (π+t) - if i ∈ phaseSet a then π else 0

theorem phaseError_bound (ha : cap a 1) (ht : t ∈ Set.Icc (-rim) rim) (i : Fin n) :
    |phaseError a t i| ≤ 11*π/20 := by
  have hl : 9*π/10 ≤ π+t := by unfold rim at ht; linarith [ht.1]
  have hu : π+t ≤ 11*π/10 := by unfold rim at ht; linarith [ht.2]
  have hp : 0 ≤ π+t := by linarith [pi_pos]
  rw [phaseError,abs_le]
  split
  · rename_i hi
    simp only [phaseSet,mem_filter,mem_univ,true_and] at hi
    have h₁ := mul_le_mul_of_nonneg_right hi hp
    have h₂ := mul_le_of_le_one_left hp (ha i)
    constructor <;> linarith only [h₁,h₂,hu,hl,pi_pos]
  rename_i hi
  simp only [phaseSet,mem_filter,mem_univ,true_and,not_le] at hi
  have h₁ := mul_le_mul_of_nonneg_right hi.le hp
  constructor <;> linarith only [h₁,hu,pi_pos,mul_nonneg (abs_nonneg (a i)) hp]

theorem phaseError_prod (a : Vec n) (t : ℝ) :
    cubeCos a (π+t) = (-1:ℝ)^(phaseSet a).card * ∏ i, cos (phaseError a t i) := by
  have he (i : Fin n) : cos (|a i| * (π+t)) =
      (if i ∈ phaseSet a then (-1:ℝ) else 1) * cos (phaseError a t i) := by
    unfold phaseError
    split <;> simp [cos_sub_pi]
  rw [cubeCos_prod]
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const]

def parityPenalty (k : ℕ) : ℝ := if Odd k then 1 else 4/5

theorem parityPenalty_pos (k : ℕ) : 0 < parityPenalty k := by
  unfold parityPenalty
  split <;> norm_num

theorem parityPenalty_le (k : ℕ) : parityPenalty k ≤ 1 := by
  unfold parityPenalty
  split <;> norm_num

theorem phaseError_estimate (ha : cap a 1) (ht : t ∈ Set.Icc (-rim) rim) :
    -cubeCos a (π+t) ≤ parityPenalty (phaseSet a).card *
      exp (-(normSq (phaseError a t) / 2)) := by
  rw [phaseError_prod,parityPenalty]
  split
  · rename_i ho
    rw [ho.neg_pow,one_pow,neg_one_mul,neg_neg,one_mul]
    exact phase_prod_upper _ (phaseError_bound ha ht)
  rename_i he
  have hev := Nat.not_odd_iff_even.mp he
  rw [hev.neg_pow,one_pow,one_mul]
  exact phase_prod_lower _ (phaseError_bound ha ht)

theorem scaled_residual_energy (ha : normSq a = 1) (s : Finset (Fin n)) (v z : ℝ) :
    (∑ i, (|a i| * v - if i ∈ s then z else 0)^2) =
      (v-z*mass s a)^2 + z^2*(s.card - mass s a^2) := by
  unfold normSq at ha
  unfold mass
  simp only [sub_sq,mul_pow,sq_abs,mul_ite,mul_zero,ite_pow,zero_pow (by decide : 2 ≠ 0),
    sum_add_distrib,sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,
    ← sum_mul,← mul_sum,ha]
  ring

theorem phaseError_energy (ha : normSq a = 1) (hb : 0 < B) (t : ℝ) :
    let s := phaseSet (capScale a B)
    normSq (phaseError (capScale a B) t) =
      ((π+t)/B - π*mass s a)^2 + π^2*(s.card - mass s a^2) := by
  dsimp only
  rw [← scaled_residual_energy ha]
  simp only [normSq,phaseError,capScale,abs_div,abs_of_pos hb,div_mul_eq_mul_div,
    mul_div_assoc]

end SmallCaps

