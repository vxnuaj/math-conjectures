import EvenKhintchine.FiveFrame

noncomputable section
namespace EK.Five
open Real Finset Transition
variable {n : ℕ} {a b : Fin n → ℝ} {u : ℝ} {w : Vec}

theorem unit_bound (ha : ∑ i, a i^2=1) (i : Fin n) : a i ≤ 1 := by
  have hh := single_le_sum (s:=univ) (f:=fun i => a i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [ha] at hh
  nlinarith

theorem cost_le (hn : 0 < n) (ha : ∑ i,a i^2=1) (hb : ∑ i,b i^2=1)
    (hnn : ∀ i,0 ≤ a i) (hbn : ∀ i,0 ≤ b i) :
    Transition.cost a b ≤ 5 * ∑ i,(a i-b i)^2 := by
  have h1 := sum_le_sum (s:=univ) fun i _ =>
    show (a i^2-b i^2)^2 ≤ 4*(a i-b i)^2 by
      rw [sq_sub_sq,mul_pow]
      have hh : (a i+b i)^2 ≤ 4 :=
        (pow_le_pow_left₀ (add_nonneg (hnn i) (hbn i))
          (by linarith [unit_bound ha i,unit_bound hb i] : a i+b i ≤ 2) 2).trans_eq (by norm_num)
      exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  rw [← mul_sum] at h1
  have h2 := div_le_self (show 0 ≤ ∑ i,(a i-b i)^2 by positivity)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold Transition.cost
  simp only [abs_of_nonneg (hnn _)]
  linarith only [h1,h2]

theorem cost_scaled (hn : 0 < n) (ha : ∑ i,a i^2=1) (hb : ∑ i,b i^2=1)
    (hnn : ∀ i,0 ≤ a i) (hbn : ∀ i,0 ≤ b i)
    {s t : ℝ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    Transition.cost a b ≤ 2 * ∑ i,(s*a i-t*b i)^2 := by
  have hh : (∑ i,(s*a i-t*b i)^2) = (s-t)^2+s*t*(∑ i,(a i-b i)^2) := by
    have h (i : Fin n) : (s*a i-t*b i)^2 =
        (s^2-s*t)*a i^2+(t^2-s*t)*b i^2+s*t*(a i-b i)^2 := by ring
    simp only [h,sum_add_distrib,← mul_sum,ha,hb]
    ring
  have h1 : 5 ≤ 2*s*t := by nlinarith
  rw [hh]
  linarith only [cost_le hn ha hb hnn hbn,sq_nonneg (s-t),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ∑ i,(a i-b i)^2)]

theorem Frame.flat_dist (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Transition.cost (vec u w) (flat 5) ≤ 2*u^2 := by
  have h1 : (2:ℝ) ≤ √(5:ℝ) := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
  have he (i) : (scale u*vec u w i-√(5:ℝ)*flat 5 i)^2=u^2*w i^2 := by
    rw [vec,flat,mul_div_cancel₀ _ (scale_pos u).ne']
    push_cast
    rw [mul_div_cancel₀ _ (by positivity),row];ring
  have hh := cost_scaled (by decide) (h.vec_unit u) (flat_unit (by decide : 0<5))
    (h.vec_nn hu) (fun i => by unfold flat;positivity) (scale_ge u) h1
  simpa only [he,← mul_sum,h.sq,mul_one] using hh

theorem Frame.max_loss (h : Frame w) :
    ∃ j, 1-w j ≤ loss w := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ w univ_nonempty
  have hh := sum_le_sum (s:=univ) fun i hi =>
    mul_le_mul_of_nonneg_left (hj i hi) (sq_nonneg (w i))
  simp only [← sum_mul,h.sq,one_mul,← pow_succ] at hh
  exact ⟨j,sub_le_sub_left hh _⟩

theorem Frame.pad_dist (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    padCost (vec u w) ≤ 18*(1-u)^2+16*u^3*loss w := by
  obtain ⟨j,hj⟩ := h.max_loss
  have he (i) : (scale u*vec u w i-2*pad j i)^2 =
      u^2*w i^2 + if i=j then 1-2*u*w i else 0 := by
    have h4 : √(4:ℝ)=2 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)];norm_num
    rw [vec,mul_div_cancel₀ _ (scale_pos u).ne',pad,row]
    push_cast
    rw [h4]
    split <;> ring
  have hh := cost_scaled (by decide) (h.vec_unit u) (pad_unit (by decide : 0<4) j)
    (h.vec_nn hu) (pad_nonneg _) (scale_ge u) (le_refl 2)
  simp only [he,sum_add_distrib,← mul_sum,h.sq,sum_ite_eq',mem_univ,if_true] at hh
  apply le_trans (inf'_le _ (mem_univ j))
  apply hh.trans
  have h0 := hu.1
  have h2 := h.loss_nn
  rcases le_or_gt u (1/2) with h'|h'
  · have h3 : -1 ≤ w j := (abs_le.mp (h.abs_bound j)).1
    nlinarith [mul_nonneg (show 0 ≤ u^3 by positivity) h2,mul_le_mul_of_nonneg_left h3 h0]
  · have h3 : u ≤ 4*u^3 := by nlinarith [mul_nonneg h0 (sq_nonneg (u-1/2))]
    linarith only [mul_le_mul_of_nonneg_left hj h0,
      mul_le_mul_of_nonneg_right h3 h2,sq_nonneg (1-u)]

end EK.Five
