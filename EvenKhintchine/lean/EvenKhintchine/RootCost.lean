import EvenKhintchine.RootMaximum
import EvenKhintchine.BranchCost

noncomputable section
namespace EK.SqrtChord
open Real Finset Transition
variable {m : ℕ} {a : Fin (m+1) → ℝ} {p : ℝ}

theorem tiny (hm : 0 < m) (ha : ∑ i,a i^2=1) (hs : ∑ i,|a i| ≤ √(m:ℝ)) :
    ∃ j, a j^2 ≤ (m:ℝ)*(fourth a-1/m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  let r (i : Fin (m+1)) := √(m:ℝ)*|a i|
  have hn (i) : 0 ≤ r i := by unfold r;positivity
  have he (i) : r i^2 = m*a i^2 := by simp [r,mul_pow,sq_sqrt]
  have h1 : ∑ i,r i ≤ m := by
    unfold r
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hm0.le)
  have h2 : 1 ≤ ∑ i,(r i-1)^2 := by
    simp only [sub_sq,he,sum_add_distrib,sum_sub_distrib,mul_one,one_pow,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha]
    push_cast;linarith
  obtain ⟨j,_,hj⟩ := exists_min_image univ r univ_nonempty
  have h3 : r j^2 ≤ ∑ i,r i*(r i+2)*(r i-1)^2 := by
    apply (le_mul_of_one_le_right (sq_nonneg _) h2).trans
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith only [hn i,pow_le_pow_left₀ (hn j) (hj i hi) 2]
  have h4 (i) : r i*(r i+2)*(r i-1)^2 = (m:ℝ)^2*a i^4-3*m*a i^2+2*r i := by
    rw [show r i*(r i+2)*(r i-1)^2=(r i^2)^2-3*r i^2+2*r i by ring,he];ring
  simp only [h4,sum_add_distrib,sum_sub_distrib,← mul_sum,ha,he] at h3
  refine ⟨j,le_of_mul_le_mul_left ?_ hm0⟩
  rw [mul_sub, mul_one_div,div_self hm0.ne']
  unfold fourth
  linarith only [h3,h1]

theorem pad_cost (hm : 0 < m) (ha : ∑ i,a i^2=1) (hs : ∑ i,|a i| ≤ √(m:ℝ)) :
    padCost a ≤ 7*(fourth a-1/m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨j,hj⟩ := tiny hm ha hs
  apply le_trans (inf'_le (fun j => Transition.cost a (pad j)) (mem_univ j))
  have he (i) : (a i^2-pad j i^2)^2 =
      (a i^4-2/m*a i^2+(1/(m:ℝ))^2)+
      (if i=j then 2/m*a i^2-(1/(m:ℝ))^2 else 0) := by
    rw [pad]
    split
    · ring
    rw [div_pow,sq_sqrt hm0.le]
    ring
  have h1 : (∑ i,(a i^2-pad j i^2)^2) = fourth a - 1/m + 2/m*a j^2 := by
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,ha,sum_ite_eq',mem_univ,if_true,fourth]
    push_cast; field_simp;ring
  have h2 (i) : (|a i|-pad j i)^2 ≤
      m*(a i^2-pad j i^2)^2+(if i=j then a i^2 else 0) := by
    rw [pad];split
    · rw [sub_zero,sq_abs];exact le_add_of_nonneg_left (by positivity)
    let x : ℝ := 1/√(m:ℝ)
    have hx : x^2=1/(m:ℝ) := by simp [x,sq_sqrt]
    have h0 : 0 ≤ x := by unfold x;positivity
    have h3 : 1/(m:ℝ) ≤ (|a i|+x)^2 := by nlinarith [abs_nonneg (a i)]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (|a i|-x))
    rw [← mul_pow,← sq_sub_sq,sq_abs,one_div,inv_mul_le_iff₀ hm0] at h4
    exact h4.trans (le_add_of_nonneg_right le_rfl)
  have h3 := sum_le_sum (s:=univ) fun i _ => h2 i
  rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos (mem_univ _)] at h3
  have hh : 2/(m:ℝ)*a j^2 ≤ 2*(fourth a-1/m) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm0];linarith only [hj]
  have h4 : (∑ i,(a i^2-pad j i^2)^2) ≤ 3*(fourth a-1/m) := by linarith only [h1,hh]
  have h5 : (∑ i,(|a i|-pad j i)^2)/(↑(m+1:ℕ):ℝ) ≤ 4*(fourth a-1/m) := by
    refine le_trans (div_le_div_of_nonneg_left (by positivity) hm0 (by push_cast;linarith)) ?_
    rw [div_le_iff₀ hm0]
    linarith only [h3,hj,mul_le_mul_of_nonneg_left h4 hm0.le]
  unfold Transition.cost
  linarith only [h4,h5]

theorem low (hm : 6 ≤ m) (he : Even m)
    (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| ≤ √(m:ℝ)) (hp : 2 < p) (hq : p < 3) :
    moment a p + (p-2)/70000*padCost a ≤ moment (flat m) p := by
  linarith only [low_fourth hm he ha hs hp hq,
    mul_le_mul_of_nonneg_left (pad_cost (by omega) ha hs) (sub_nonneg.mpr hp.le)]

theorem low_log (hm : 6 ≤ m) (he : Even m)
    (ha : ∑ i,a i^2 = 1) (hs : ∑ i,|a i| ≤ √(m:ℝ)) :
    entropy a + padCost a/70000 ≤ entropy (flat m) := by
  let j : Fin (m+1) := 0
  have h0 : moment (pad j) = moment (flat m) := funext (pad_value j)
  have h1 := deriv_moment (pad j)
  rw [h0] at h1
  rw [← h1.unique (deriv_moment (flat m))]
  apply endpoint (ha.trans (pad_unit (by omega) j).symm)
  intro p hp hq
  rw [h0]
  linarith only [low hm he ha hs hp hq]

end EK.SqrtChord
