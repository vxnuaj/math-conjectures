import EvenKhintchine.TwoBest
import EvenKhintchine.BranchCost

/-! Control of the low ℓ₁ region by the fourth moment. -/
noncomputable section
namespace EK.Three
open Real Finset Cube Transition
abbrev Vec := Fin 3 → ℝ
variable {a : Vec} {p : ℝ}

theorem small_entry (ha : ∑ i,a i^2=1) (hs : ∑ i,|a i|≤√2) :
    ∃ j, a j^2 ≤ 36*((∑ i,a i^4)-1/2) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => a i^2) univ_nonempty
  have hj' : a j^2 ≤ 1/3 := by
    have hh := sum_le_sum (s:=univ) hj
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha] at hh
    push_cast at hh;linarith
  let r (i : Fin 3) := √2*|a i|
  have hn (i) : 0 ≤ r i := by unfold r;positivity
  have h1 : ∑ i,r i ≤ 2 := by
    unfold r
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
      (mul_self_sqrt (by norm_num))
  have he (i) : r i^2=2*a i^2 := by simp [r,mul_pow,sq_sqrt]
  have h2 : r j ≤ 5/6 := by nlinarith [he j]
  have h3 := mul_le_mul_of_nonneg_left (show 1/36 ≤ (r j-1)^2 by nlinarith)
    (show 0 ≤ r j*(r j+2) by have := hn j;positivity)
  have h4 := single_le_sum (s:=univ) (f:=fun i => r i*(r i+2)*(r i-1)^2)
    (fun i _ => by have := hn i;positivity) (mem_univ j)
  have h5 (i) : r i*(r i+2)*(r i-1)^2=4*a i^4-6*a i^2+2*r i := by
    rw [show r i*(r i+2)*(r i-1)^2=(r i^2)^2-3*r i^2+2*r i by ring,he];ring
  simp only [h5,sum_add_distrib,sum_sub_distrib,← mul_sum,ha] at h4
  have h6 : r j^2 ≤ r j := by nlinarith [hn j]
  refine ⟨j,?_⟩
  rw [h5] at h3
  linarith only [h1,h3,h4,h6,he j,sq_nonneg (a j)]

theorem cost_fourth (ha : ∑ i,a i^2=1) (j : Fin 3) :
    padCost a ≤ 2*((∑ i,a i^4)-1/2)+3*a j^2 := by
  apply le_trans (inf'_le (fun j => Transition.cost a (pad j)) (mem_univ j))
  have he (i : Fin 3) : (a i^2-pad j i^2)^2 =
      (a i^4-a i^2+1/4)+(if i=j then a i^2-1/4 else 0) := by
    rw [pad]
    split
    · ring
    push_cast
    rw [div_pow,sq_sqrt (by norm_num)]
    ring
  have hh (i : Fin 3) : (|a i|-pad j i)^2 ≤
      2*(a i^2-pad j i^2)^2+(if i=j then a i^2 else 0) := by
    rw [pad];split
    · simp only [sub_zero,sq_abs,zero_pow (by decide : (2:ℕ) ≠ 0)]
      linarith only [sq_nonneg (a i^2)]
    push_cast
    let x : ℝ := 1/√2
    have hx : x^2=1/2 := by simp [x,sq_sqrt]
    have h0 : 0 ≤ x := by unfold x;positivity
    have h1 : 1/2 ≤ (|a i|+x)^2 := by nlinarith [abs_nonneg (a i)]
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (|a i|-x))
    rw [← mul_pow,← sq_sub_sq,sq_abs] at h2
    change (|a i|-x)^2 ≤ 2*(a i^2-x^2)^2+0
    linarith only [h2]
  have h1 : (∑ i,(a i^2-pad j i^2)^2)=(∑ i,a i^4)-1/2+a j^2 := by
    simp only [he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,ha,sum_ite_eq',mem_univ,if_true]
    push_cast;ring
  have h2 := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_univ _)] at h2
  unfold Transition.cost
  push_cast
  linarith only [h1,h2,sq_nonneg (a j),show 0 ≤ ∑ i,(a i^2-pad j i^2)^2 by positivity]

theorem low (ha : ∑ i,a i^2=1) (hs : ∑ i,|a i|≤√2)
    (hp : 2 < p) (hu : p < 4) :
    moment a p+(p-2)/220*padCost a ≤ moment (flat 2) p := by
  obtain ⟨j,hj⟩ := small_entry ha hs
  have hh : padCost a ≤ 110*((∑ i,a i^4)-1/2) := by
    linarith only [cost_fourth ha j,hj]
  have hn : 0 ≤ (∑ i,a i^4)-1/2 := by linarith only [hj,sq_nonneg (a j)]
  have h1 := Pair.low (d:=p/2-1) ha hs (by linarith) (by linarith)
  rw [show 2*(1+(p/2-1))=p by ring] at h1
  have h2 : (p-2)/2 ≤ 2*Pair.gain (p/2-1) := by
    linarith only [Pair.gain_lower (p/2-1),mul_le_mul_of_nonneg_left
      (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) (show 0 ≤ p/2-1 by linarith)]
  rw [Pair.value_flat hp]
  linarith only [h1,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp.le),
    mul_le_mul_of_nonneg_right h2 hn]

end EK.Three
