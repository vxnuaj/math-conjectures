import SmallCaps.InverseLocate

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {A d e w : Vec n} {p : Fin n → ℤ}

theorem scaled_norm (e : Vec n) (a : ℝ) : normSq (fun i => a*e i) = a^2*normSq e := by
  simp only [normSq,mul_pow,mul_sum]

theorem lin_scaled (e : Vec n) (a : ℝ) (x : Cube n) :
    lin (fun i => a*e i) x = a*lin e x := by simp [lin,mul_sum,mul_assoc]

theorem scaled_orth (he : orth d e) (a : ℝ) : orth d (fun i => a*e i) := by
  unfold orth
  simp_rw [mul_left_comm (d _) a,← mul_sum,show ∑ i, d i*e i = 0 from he,mul_zero]

theorem dev_lin (hp : phaseParity o p) (d : Vec n) (a : ℝ) (x : Cube n) :
    ∃ l : ℤ, lin (dev d p a) x = a*lin d x - l ∧ (-1:ℝ)^l = sign o := by
  let k := ∑ i, if x i then (0:ℤ) else p i
  refine ⟨(∑ i,p i) - 2*k,?_,?_⟩
  · have he (i : Fin n) : (p i:ℝ)*X x i = p i - 2*(if x i then 0 else (p i:ℝ)) := by
      unfold X
      split <;> ring
    simp only [lin,dev,k,sub_mul,he,sum_sub_distrib,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_sum,Int.cast_ite,Int.cast_zero,mul_sum,mul_assoc]
  have hh : Even (2*k) := ⟨k,two_mul k⟩
  rw [zpow_sub₀ (by norm_num),hh.neg_one_zpow,div_one,parity_right hp]

theorem dev_mod (hp : phaseParity false p) (d : Vec n) (a : ℝ) (l : ℕ) (x : Cube n) :
    cos (lin (fun i => π*l*dev d p a i) x) = cos (π*l*a*lin d x) := by
  obtain ⟨m,hm,he⟩ := dev_lin hp d a x
  change (-1:ℝ)^m = 1 at he
  rw [lin_scaled,hm,show π*l*(a*lin d x - m) = π*l*a*lin d x - ((m*(l:ℤ):ℤ):ℝ)*π by
    push_cast; ring,cos_sub_int_mul_pi,zpow_mul,he,one_zpow,one_mul]

theorem select_multiple (hs : 0 < s) (hu : s ≤ 1/10) :
    ∃ l : ℕ, 1/2 ≤ π*l*s ∧ π*l*s ≤ 1 := by
  let x := (1/2)/(π*s)
  have hp := Nat.le_ceil x
  have he := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)
  have h1 := (div_le_iff₀ (by positivity : 0 < π*s)).mp hp
  have h2 := mul_lt_mul_of_pos_right he (show 0 < π*s by positivity)
  rw [add_mul,show x*(π*s) = 1/2 by unfold x; field_simp] at h2
  exact ⟨⌈x⌉₊,by linarith only [h1],
    by linarith only [h2,mul_le_mul pi_lt_four.le hu hs.le (by norm_num)]⟩

theorem Row.shift_near (H : Row d B) (hw : normSq w ≤ 1)
    (hl : 1/4 ≤ normSq w) (he : orth d w) (ht : |t| ≤ √B/20) :
    shifted d w t ≤ 9/10*QI.normal B 0 t := by
  have h1 (i : Fin n) : |d i*t+w i| ≤ 11*π/20 := by
    have h2 : w i^2 ≤ normSq w :=
      single_le_sum (f := fun j => w j^2) (fun j _ => sq_nonneg _) (mem_univ i)
    have h3 : |w i| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs]; linarith only [h2,hw]) (by norm_num)
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [h3,H.coord i,pi_gt_three,mul_le_mul_of_nonneg_left ht (abs_nonneg (d i))]
  apply (phase_prod_upper (fun i => d i*t+w i) h1).trans
  have h2 := H.pythagoras he t 1
  simp only [one_mul,one_pow] at h2
  rw [h2,normal_zero,env,show ∀ x y : ℝ, -((x+y)/2) = -(y/2)+ -(x/2) by intros; ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  linarith only [add_one_le_exp (normSq w/2),hl]


theorem Row.shift_middle (H : Row d B) (hw : normSq w ≤ 1)
    (ht : √B/20 ≤ |t|) (hu : |t| ≤ 1/2) :
    |shifted d w t| ≤ 1500000*fee B 0 t := by
  have hh : env 8 (t/B) ≤ env 16 (t/B) := exp_le_exp.mpr (by linarith only [sq_nonneg (t/B)])
  have he := narrow H.pos (show √B/20 ≤ |t-0| by simpa using ht)
  rw [sub_zero] at he
  linarith only [H.shifted_center hw hu,he,hh]

theorem Row.shifted_upper (H : Row d B) (hw : normSq w ≤ 1)
    (hl : 1/4 ≤ normSq w) (he : orth d w) :
    modAvg d w π ≤ 9/10*(B*Tilt.mass0)+60000000000*B^2 := by
  have hc : Continuous (fun t => tent π t*shifted d w t) := (tent_cont _).mul (shifted_cont _ _)
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-π) π) :
      tent π t*shifted d w t ≤ 9/10*QI.normal B 0 t + 5000000000*fees B 0 π (-π) t := by
    have h₁ := fees_pos H.pos 0 π (-π) t
    have h₂ := normal_pos B 0 t
    rcases le_total |t| (1/2) with h|h
    · rcases le_total |t| (√B/20) with h'|h'
      · have h3 := mul_le_mul_of_nonneg_left (H.shift_near hw hl he h') (tent_pos pi_pos ht)
        linarith only [h3,mul_le_of_le_one_left h₂.le (tent_le pi_pos t),h₁]
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_of_nonneg (tent_pos pi_pos ht)]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (tent_le pi_pos t))
      linarith only [h₁,h₂,H.shift_middle hw h' h,(fee_mem H.pos 0 π (-π) t).1]
    linarith only [h₁,h₂,(le_abs_self _).trans (H.far hw h (abs_le.mpr ht))]
  unfold modAvg
  linarith only [budget_upper hc H.pos pi_pos (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num : (0:ℝ) ≤ 5000000000) hb]

end SmallCaps.QI

