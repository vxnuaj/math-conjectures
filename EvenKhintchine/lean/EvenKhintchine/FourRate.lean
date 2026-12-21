import EvenKhintchine.Four
import EvenKhintchine.Odd
import EvenKhintchine.Quantitative
import EvenKhintchine.Endpoint

noncomputable section
namespace EK.Four
open Finset

theorem reflect_twice (y : V) : reflect (reflect y) = y := by
  funext i
  simp only [refl_formula,Fin.sum_univ_four]
  ring

private theorem tail_lower {p q : V} {z t v : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (ht : 15 < t)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (hp' : ∀ i, 0 ≤ p i) (hq' : ∀ i, 0 ≤ q i)
    (hm : (∑ i, p i ^ 2) + (∑ i, q i ^ 2) = 5/4-v)
    (ha : 1 - ∑ i, p i ^ 2 ≤ 8*v) (hv : 0 ≤ v) :
    v/2/t ≤ (∑ i, left z t (p i)) - ∑ i, right z t (q i) := by
  have ht' : 0 < t := by linarith
  have hl : (1-∑ i, p i ^ 2)/(t+1) ≤ ∑ i, left z t (p i) := by
    conv_lhs => rw [← hp,← sum_sub_distrib,sum_div]
    refine sum_le_sum fun i _ => ?_
    have h0 := hp' i
    have h1 : p i ≤ 1 := (single_le_sum (f:=p) (fun j _ => hp' j) (mem_univ i)).trans hp.le
    have h2 := sub_nonneg.mpr h1
    have h3 := hz.1
    have h4 := hz.2
    rw [show p i - p i^2 = p i*(1-p i)^2+(1-p i)*(-p i)^2 by ring,add_div]
    unfold left
    refine add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      (div_le_div_of_nonneg_left (by positivity) ?_ ?_) <;> nlinarith
  have hr : (∑ i, right z t (q i)) ≤ ((∑ i, q i ^ 2)-1/4)/t := by
    have he : (∑ i, q i ^ 2)-1/4 = ∑ i, (q i-1/4)^2 := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hq]
      norm_num; ring
    rw [he,sum_div]
    apply sum_le_sum
    intro i _
    unfold right
    apply div_le_div_of_nonneg_left (sq_nonneg _) ht'
    nlinarith [hz.2,mul_nonneg hz.1.le (hq' i)]
  refine le_trans ?_ (sub_le_sub hl hr)
  field_simp
  linarith only [ha,hm,congrArg (fun x : ℝ => t*x) hm,mul_nonneg (sub_nonneg.mpr ht.le) hv]

private theorem mass_control (a : V) (ha : ∑ i, a i^2 = 1) (ha' : ∀ i, 0 ≤ a i) :
    1 - ∑ i, (had a i^2)^2 ≤ 8*defect a := by
  let u := had a 0
  have h2 : (u^2)^2 ≤ ∑ i, (had a i^2)^2 :=
    single_le_sum (f:=fun i => (had a i ^2)^2) (fun i _ => sq_nonneg _) (mem_univ 0)
  have he : 4*(1-u) = 2 * ∑ i, (a i-1/2)^2 := by
    change 4*(1-(a 0+a 1+a 2+a 3)/2) = _
    simp only [Fin.sum_univ_four] at ha ⊢
    linarith
  have h3 : 4*(1-u) ≤ 8*defect a := by
    rw [he,defect,mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    norm_num
    linarith only [mul_nonneg (sq_nonneg (a i-1/2)) (mul_nonneg (ha' i)
      (show 0 ≤ a i + 1 by linarith [ha' i]))]
  linarith only [h2,h3,sq_nonneg (u^2-1),sq_nonneg (u-1)]

theorem uncertainty_rate (y : V) (hy : ∑ i, y i ^ 2 = 1) {r : ℝ} (hr : r ∈ Set.Ioo 1 2)
    {v : ℝ} (hv : 0 ≤ v) (hm : (∑ i, (reflect y i ^ 2)^2) + (∑ i, (y i ^ 2)^2) = 5/4-v)
    (ha : 1 - ∑ i, (reflect y i ^ 2)^2 ≤ 8*v) :
    (∑ i, (reflect y i ^ 2)^r) + (∑ i, (y i ^ 2)^r) + r*(r-1)^2*v/60 ≤ 1+4*((1:ℝ)/4)^r := by
  let p := fun i => reflect y i^2
  let q := fun i => y i^2
  have hp : ∑ i, p i = 1 := (norm y).trans hy
  have hq : ∑ i, q i = 1 := hy
  change (∑ i, (p i)^2) + (∑ i, (q i)^2) = 5/4-v at hm
  let w : Fin 4 × Fin 3 → ℝ := fun a => ![p a.1,1-p a.1,-1] a.2
  let x : Fin 4 × Fin 3 → ℝ := fun a => ![p a.1,p a.1,1/4] a.2
  let d : Fin 4 × Fin 3 → ℝ := fun a => ![1-p a.1,-p a.1,q a.1-1/4] a.2
  have hx : ∀ i, 0 ≤ x i := by
    rintro ⟨i,j⟩; fin_cases j <;> norm_num [x,p] <;> positivity
  have hd : ∀ i, 0 ≤ x i+d i := by
    rintro ⟨i,j⟩; fin_cases j <;> norm_num [x,d,q]; nlinarith [sq_nonneg (y i)]
  have h0 : ∑ i, w i*d i*(x i)^(r-1) = 0 := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
    have h (i) : p i*(1-p i)*p i^(r-1)+(1-p i)* -p i*p i^(r-1) = 0 := by ring
    simp only [h,zero_add,neg_mul,sum_neg_distrib,← sum_mul]
    norm_num [hq]
  have h := quantitative_path w x d hr hx hd h0 hv (by
    intro z hz t ht
    have hh := tail_lower hz ht hp hq (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hm ha hv
    rw [← sum_sub_distrib] at hh
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,neg_one_mul,neg_div,sub_eq_add_neg,left,right,p,q]
      using hh) (by
    intro z hz t ht
    have hh := compare y hy hz ht
    rw [← sub_nonneg,← sum_sub_distrib] at hh
    simpa only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ,neg_one_mul,neg_div,sub_eq_add_neg,left,right,p,q]
      using hh)
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,x,d,Matrix.cons_val_zero,
    Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ] at h
  have hr0 : r ≠ 0 := by linarith [hr.1]
  have he (i) : p i*p i^r+(1-p i)*p i^r = p i^r := by ring
  simp only [he,add_sub_cancel,add_neg_cancel,
    Real.zero_rpow hr0,Real.one_rpow,mul_zero,mul_one,add_zero,neg_one_mul,
    sum_add_distrib,sum_neg_distrib,hp] at h
  norm_num at h
  change (∑ i, p i^r) + (∑ i, q i^r) + r*(r-1)^2*v/60 ≤ _
  linarith
end Four

theorem four_stability {p : ℝ} (hp : 2 < p) (hq : p < 4) (a : Fin 4 → ℝ)
    (ha : ∑ i, a i^2 = 1) :
    moment a p + (p-2)^2 * defect a / 480 ≤ moment (flat 4) p := by
  let b := fun i => |a i|
  have hb : ∑ i, b i^2 = 1 := by simpa [b] using ha
  have hd : defect a = defect b := by simp [defect,b]
  have hv : 0 ≤ defect b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let r := p/2
  have hr : r ∈ Set.Ioo (1:ℝ) 2 := by unfold r; constructor <;> linarith
  have he := Four.collision b hb
  rw [add_comm] at he
  have hu := Four.uncertainty_rate (Four.reflect (Four.had b))
    ((Four.norm _).trans (Four.had_unit b hb)) hr hv
    (by rw [Four.reflect_twice]; exact he)
    (by rw [Four.reflect_twice]; exact Four.mass_control _ hb (fun _ => abs_nonneg _))
  rw [Four.reflect_twice,add_comm (∑ i, (Four.had b i ^ 2)^r)] at hu
  have hf : 1/2 ≤ (4:ℝ)^r/8 := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hr.1.le
    rw [Real.rpow_one] at this
    linarith
  rw [moment_moduli (b:=b) (a:=a) (fun i => rfl),hd,show p = 2*r by unfold r;ring,
    Four.formula,Four.formula_flat hr.1]
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ (4:ℝ)^r/8 by positivity)
  have hj : 1/2 ≤ (4:ℝ)^r/8*r := by nlinarith [hr.1]
  linarith only [ht,mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg (r-1)) hv)]

theorem four_pair_gap {p : ℝ} (hp : 2 < p) :
    moment (flat 4) p - moment padded p = ((2:ℝ)^((p-2)/2)-1)^2/2 := by
  let r := p/2
  have hr : 1 < r := by unfold r; linarith
  have hq : r ≠ 0 := by linarith
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : (∑ i, (Four.reflect (Four.had padded) i ^ 2)^r) +
      (∑ i, (Four.had padded i^2)^r) = 4*((1:ℝ)/2)^r := by
    let x := Real.sqrt 2/2
    have h0 : Four.had padded 0 = x := by change (x+x+0+0)/2 = x; ring
    have h1 : Four.had padded 1 = x := by change (x+x-0-0)/2 = x; ring
    have ha : Four.had padded 2 = 0 := by change (x-x+0-0)/2 = 0; ring
    have hb : Four.had padded 3 = 0 := by change (x-x-0+0)/2 = 0; ring
    have hx : x^2 = 1/2 := by norm_num [x,div_pow,h2]
    simp only [Four.refl_formula,Fin.sum_univ_four,h0,h1,ha,hb,add_zero,
      show (x+x)/2=x by ring,sub_self,zero_sub,neg_sq,hx,ne_eq,zero_pow,OfNat.ofNat_ne_zero,
      not_false_eq_true,Real.zero_rpow hq,zero_add]
    ring
  have h4 : (4:ℝ)^r = ((2:ℝ)^r)^2 := by
    rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [show p = 2*r by unfold r; ring,Four.formula_flat hr,Four.formula,he,
    show (2*r-2)/2 = r-1 by ring,Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),
    Real.div_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow,h4]
  have hpos : 0 < (2:ℝ)^r := by positivity
  field_simp
  ring
end EK
