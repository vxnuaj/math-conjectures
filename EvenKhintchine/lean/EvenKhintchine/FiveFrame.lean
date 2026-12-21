import EvenKhintchine.FiveRow

noncomputable section
namespace EK.Five
open Real Finset Cube Transition
variable {a w : Vec} {u : ℝ}

theorem scale_sq (u : ℝ) : scale u^2 = 4+(1-u)^2 := sq_sqrt (by positivity)

theorem scale_ge (u : ℝ) : 2 ≤ scale u := by
  nlinarith [scale_pos u,scale_sq u,sq_nonneg (1-u)]

theorem Frame.vec_unit (h : Frame w) (u : ℝ) : ∑ i,vec u w i ^ 2 = 1 := by
  have hh (i) : vec u w i ^ 2 = (1-2*u*w i+u^2*w i^2)/(scale u)^2 := by
    rw [vec,div_pow,row];ring
  simp only [hh,← sum_div,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,h.sum,h.sq,scale_sq]
  push_cast
  field_simp;ring

theorem Frame.vec_sum (h : Frame w) (u : ℝ) :
    ∑ i,vec u w i = (5-u)/scale u := by
  simp [vec,row,← sum_div,sum_sub_distrib,← mul_sum,h.sum]

theorem Frame.vec_nn (h : Frame w) (hu : u ∈ Set.Icc (0:ℝ) 1) (i : Fin 5) : 0 ≤ vec u w i := by
  have h1 := (le_abs_self (w i)).trans (h.abs_bound i)
  apply div_nonneg _ (scale_pos u).le
  rw [row]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right hu.1 h1).trans hu.2)

theorem choose_scale (ha : ∑ i,a i^2 = 1) (hs : 2 ≤ ∑ i,a i) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, (5-u)/scale u = ∑ i,a i := by
  let f := fun x : ℝ => (5-x)/scale x
  have hc : Continuous f := by
    apply Continuous.div (by fun_prop)
    · unfold scale;fun_prop
    · exact fun x => (scale_pos x).ne'
  have h1 : f 1 = 2 := by
    unfold f;rw [div_eq_iff (scale_pos _).ne']
    nlinarith [scale_sq 1,scale_pos 1]
  have ht := sum_mul_sq_le_sq_mul_sq univ a (fun _ => (1:ℝ))
  norm_num [ha] at ht
  have h2 : ∑ i,a i ≤ f 0 := by
    have hh : f 0 = scale 0 := by
      unfold f;rw [div_eq_iff (scale_pos _).ne']
      nlinarith [scale_sq 0]
    rw [hh];nlinarith [scale_sq 0,scale_pos 0]
  exact intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (∑ i,a i) ∈ Set.Icc (f 1) (f 0) from ⟨by rwa [h1],h2⟩)

theorem frame_exists (ha : ∑ i,a i^2 = 1) (hs : 2 ≤ ∑ i,a i) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, ∃ w, Frame w ∧ a = vec u w := by
  obtain ⟨u,hu,he⟩ := choose_scale ha hs
  have hd := scale_pos u
  have h1 : ∑ i, (1-scale u*a i) = u := by
    rw [sum_sub_distrib,← mul_sum,← he,mul_div_cancel₀ _ hd.ne']
    norm_num
  have h2 : ∑ i, (1-scale u*a i)^2 = u^2 := by
    have hh (i) : (1-scale u*a i)^2 = 1-2*scale u*a i+(scale u)^2*a i^2 := by ring
    simp only [hh,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_sum,ha,← he]
    rw [mul_assoc,mul_div_cancel₀ _ hd.ne',scale_sq]
    push_cast;ring
  refine ⟨u,hu,?_⟩
  rcases hu.1.eq_or_lt with rfl|h
  · refine ⟨point,point_frame,?_⟩
    funext i
    have ht := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (1-scale 0*a i))).mp
      (h2.trans (by norm_num)) i (mem_univ i)
    rw [sq_eq_zero_iff,sub_eq_zero] at ht
    rw [vec,row,zero_mul,sub_zero,eq_div_iff hd.ne',ht,mul_comm]
  let w : Vec := fun i => (1-scale u*a i)/u
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · simp only [w,← sum_div,h1,div_self h.ne']
  · simp only [w,div_pow,← sum_div,h2,div_self (by positivity : u^2 ≠ 0)]
  · funext i
    rw [vec,row,eq_div_iff hd.ne']
    unfold w
    rw [mul_div_cancel₀ _ h.ne'];ring

end EK.Five
