import SmallCaps.RoundScalar

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

def lossY (d : Vec n) := E fun x => price (lin d x)
def freq (d : Vec n) := cubeCos d (2*π)
def twice (d : Vec n) := cubeCos d (4*π)

theorem quartic_lossY (d : Vec n) :
    normSq d-(81/16)*normSq d^2 ≤ lossY d := by
  have h := E_le (n:=n) (fun x => price_quartic (lin d x))
  rw [E_sub,E_mul,Grid.mean_square] at h
  unfold lossY
  linarith only [h,Grid.mean_four d]

theorem freq_cost (d : Vec n) :
    π/4-freq d+(1+twice d)/12 ≤ 4*π*lossY d := by
  have h := E_le (n:=n) (fun x => price_trig (lin d x))
  rw [E_add,E_sub,E_const,E_mul,E_mul,E_mul] at h
  have he (x : Cube n) : cos (lin d x*(2*π))^2 =
      (1/2)*(1+cos (lin d x*(4*π))) := by
    rw [show lin d x*(4*π)=2*(lin d x*(2*π)) by ring,cos_two_mul]
    ring
  simp_rw [he,E_mul,E_add,E_const] at h
  apply le_of_mul_le_mul_left _ pi_pos
  unfold freq twice cubeCos lossY
  linarith only [h]

theorem freq_gauss (hc : cap d (1/4)) :
    freq d ≤ exp (-(2*π^2*normSq d)) := by
  have h := phase_prod_upper (fun i => |d i| * (2*π)) (fun i => by
    rw [abs_of_nonneg (by positivity : 0 ≤ |d i| * (2*π))]
    linarith only [mul_le_mul_of_nonneg_right (hc i) pi_pos.le,pi_pos])
  rw [freq,cubeCos_prod]
  simp only [normSq,mul_pow,sq_abs,← sum_mul] at h
  exact h.trans_eq (by unfold normSq;congr 1;ring)

theorem exp_27 : exp (-(27/8)) < 1/27 := by
  have h : (3:ℝ) < exp (9/8) := by
    have h₁ := mul_lt_mul_of_pos_right exp_one_gt_d9 (exp_pos (1/8))
    rw [← exp_add,show (1:ℝ)+1/8=9/8 by norm_num] at h₁
    linarith only [h₁,add_one_le_exp (1/8)]
  rw [exp_neg,← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  rw [show (27:ℝ)/8=↑(3:ℕ)*(9/8) by norm_num,exp_nat_mul]
  exact lt_of_eq_of_lt (by norm_num : (27:ℝ)=3^3)
    (pow_lt_pow_left₀ h (by norm_num) (by decide))

structure Tight (d : Vec n) (p : ℝ) : Prop where
  lo : 0 < p
  low : cap d (1/4)
  energy : lossY d ≤ p-normSq d
  linear : 3*p/4 ≤ normSq d
  price : lossY d ≤ 1/16

theorem Tight.spectral (H : Tight d p) :
    π*(1/4-p) ≤ freq d ∧ 1+twice d ≤ 12*freq d := by
  have ht : -1 ≤ twice d := by
    rw [twice,cubeCos,← E_const n (-1)]
    exact E_le fun x => neg_one_le_cos _
  have h : lossY d ≤ p/4 := by linarith only [H.energy,H.linear]
  constructor
  · linarith only [ht,freq_cost d,mul_le_mul_of_nonneg_left h pi_pos.le]
  linarith only [freq_cost d,mul_le_mul_of_nonneg_left H.price pi_pos.le]

theorem Tight.energy_low (H : Tight d p) : 13/100 < normSq d := by
  by_contra! h
  have hp : 0 < normSq d := by linarith only [H.lo,H.linear]
  linarith only [hp,mul_le_mul_of_nonneg_left h hp.le,H.energy,H.linear,quartic_lossY d]

theorem Tight.refine (H : Tight d p) (hh : freq d ≤ c) :
    1/4-c/3 ≤ p := by
  by_cases hv : p ≤ 1/4
  · linarith only [H.spectral.1,hh,mul_le_mul_of_nonneg_right pi_gt_three.le
      (sub_nonneg.mpr hv)]
  have ht : -1 ≤ twice d := by
    rw [twice,cubeCos,← E_const n (-1)]
    exact E_le fun x => neg_one_le_cos _
  linarith only [ht,H.spectral.2,hh,hv]

theorem Tight.narrow (H : Tight d p) :
    69/400 ≤ normSq d ∧ freq d < 1/27 := by
  have hπ : (49:ℝ)/5 < π^2 := by nlinarith [pi_gt_d2]
  have hL : 0 < normSq d := by linarith only [H.energy_low]
  have h (x y : ℝ) (hx : x ≤ normSq d)
      (he : exp (-(2*(49/5)*x)) ≤ y) : freq d ≤ y := by
    apply (freq_gauss H.low).trans
    apply le_trans _ he
    rw [exp_le_exp]
    linarith only [hx,mul_le_mul_of_nonneg_right hπ.le hL.le]
  have h₁ : freq d ≤ 1/10 := by
    apply h _ _ H.energy_low.le
    rw [exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (2*(49/5)*(13/100)-2))
      (sq_nonneg (exp 1))
    rw [sq,← exp_add,← exp_add,show (1:ℝ)+1+(2*(49/5)*(13/100)-2)=2*(49/5)*(13/100)
      by norm_num] at hh
    rw [exp_add] at hh
    nlinarith [exp_one_gt_d9]
  have h₂ : 3/20 ≤ normSq d := by linarith only [H.refine h₁,H.linear]
  have h₃ : freq d ≤ 3/50 := by
    apply h _ _ h₂
    rw [exp_neg,← one_div]
    apply (div_le_iff₀ (exp_pos _)).mpr
    rw [show 2*(49/5)*(3/20:ℝ)=↑(3:ℕ)*(49/50) by norm_num,exp_nat_mul]
    have hl' : (13:ℝ)/5 ≤ exp (49/50) := by
      rw [show (49:ℝ)/50=1+ -(1/50) by norm_num,exp_add]
      exact le_trans (by norm_num) (mul_le_mul exp_one_gt_d9.le
        (add_one_le_exp _) (by norm_num) (exp_pos _).le)
    linarith only [pow_le_pow_left₀ (by norm_num) hl' 3]
  have h₄ : 69/400 ≤ normSq d := by linarith only [H.refine h₃,H.linear]
  refine ⟨h₄,lt_of_le_of_lt ((freq_gauss H.low).trans (exp_le_exp.mpr ?_)) exp_27⟩
  linarith only [h₄,mul_le_mul_of_nonneg_right hπ.le hL.le]

end SmallCaps.Large

