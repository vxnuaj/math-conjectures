import EvenKhintchine.Resolvent

noncomputable section
namespace EK.Four
open Finset
abbrev V := Fin 4 → ℝ
def u (i j : Fin 4) : ℝ := (if i=j then 1 else 0) - 1/2
def reflect (y : V) (i : Fin 4) := ∑ j, u i j * y j
def mean (v : V) : ℝ := (∑ i, v i)/4

theorem refl_formula (y : V) (i) : reflect y i = y i - (∑ j, y j)/2 := by
  simp [reflect,u,sub_mul,sum_sub_distrib,← mul_sum]; ring

theorem dot (y b : V) : (∑ i, reflect y i * reflect b i) = ∑ i, y i * b i := by
  simp only [refl_formula, Fin.sum_univ_four]
  ring

theorem norm (y : V) : (∑ i, reflect y i ^ 2) = ∑ i, y i ^ 2 := by
  simpa only [sq] using dot y y

private theorem usq (i j : Fin 4) : u i j ^ 2 = 1/4 := by
  unfold u; split <;> norm_num

private theorem column (y v : V) (hy : ∑ i, y i ^ 2 = 1) (i : Fin 4)
    (x l : ℝ) (hx : x = reflect y i) (hl : l = reflect (fun j => v j*y j) i)
    {B z : ℝ} (hb : 0 < B) (hz : 0 < z) :
    2*(x*l - x^2*mean v) - (B*mean (fun j => v j ^ 2) + z*l^2) ≤
      x^2*(1-x^2)^2/(B+z) + (1-x^2)*(-x^2)^2/B := by
  have ha : 0 < B+z := by linarith
  have main : 2*x*(1-x^2)*l - (B+z)*l^2 ≤ x^2*(1-x^2)^2/(B+z) := by
    rw [le_div_iff₀ ha]
    linarith only [sq_nonneg (x*(1-x^2)-(B+z)*l)]
  let a := fun j => u i j - x*y j
  let b := fun j => u i j*v j - l*y j
  have aa : ∑ j, a j ^ 2 = 1-x^2 := by
    simp only [a, sub_sq, mul_pow, usq, sum_add_distrib, sum_sub_distrib,← mul_sum, hy]
    simp only [reflect] at hx
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp_rw [show ∀ j, 2*u i j*(x*y j) = 2*x*(u i j*y j) by intro; ring]
    rw [← mul_sum, ← hx]; ring
  have bb : ∑ j, b j ^ 2 = mean (fun j => v j ^ 2)-l^2 := by
    simp only [b, sub_sq, mul_pow, usq, sum_add_distrib, sum_sub_distrib,← mul_sum, hy]
    simp only [reflect] at hl
    simp_rw [show ∀ j, 2*(u i j*v j)*(l*y j) = 2*l*(u i j*(v j*y j)) by intro; ring]
    rw [← mul_sum, ← hl]; unfold mean; ring
  have ab : ∑ j, a j * b j = mean v - x*l := by
    have he (j) : a j * b j = 1/4*v j - l*(u i j*y j) - x*(u i j*(v j*y j)) +
        (x*l)*y j^2 := by
      unfold a b; rw [← usq i j]; ring
    simp only [reflect] at hx hl
    simp only [he, sum_add_distrib,sum_sub_distrib,← mul_sum,hy,← hx,← hl, mean]
    ring
  have rem : 2*(-x^2)*(mean v - x*l) - B*(mean (fun j => v j^2)-l^2) ≤
      (1-x^2)*(-x^2)^2/B := by
    rw [le_div_iff₀ hb]
    have hh : 0 ≤ ∑ j, ((-x^2)^2*a j^2 - (2*(-x^2)*B)*(a j*b j) + B^2*b j^2) :=
      sum_nonneg fun j _ => by linarith only [sq_nonneg ((-x^2)*a j - B*b j)]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,aa,ab,bb] at hh
    linarith only [hh]
  linarith only [main,rem]

def left (z t x : ℝ) := x*(1-x)^2/(t+(x+z*(1-x))) +
  (1-x)*(-x)^2/(t+(x+z*(-x)))
def right (z t y : ℝ) := (y-1/4)^2/(t+(1/4+z*(y-1/4)))

theorem compare (y : V) (hy : ∑ i, y i ^ 2 = 1) {z t : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (ht : 0 < t) :
    (∑ i, right z t (y i^2)) ≤ ∑ i, left z t (reflect y i^2) := by
  let v := fun j => (y j^2-1/4)/(t+(1/4+z*(y j^2-1/4)))
  let b := fun j => v j*y j
  let M := mean (fun j => v j^2)
  have hi (i) : 2*(reflect y i * reflect b i) - (2*mean v)*reflect y i^2 -
      ((t*M + ((1-z)*M)*reflect y i^2) + z*reflect b i^2) ≤ left z t (reflect y i^2) := by
    have hb : 0 < t + (1-z)*reflect y i^2 := by
      have := sub_pos.mpr hz.2
      positivity
    have h := column y v hy i _ _ rfl rfl hb hz.1
    unfold left
    unfold M b
    convert! h using 1 <;> ring_nf
  apply le_trans _ (sum_le_sum fun i _ => hi i)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,dot,norm,norm,hy]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have hr (i) : right z t (y i^2) = 2*(y i*b i) - 1/2*v i -
      ((t+(1-z)/4)*v i^2 + z*b i^2) := by
    have h : 0 < t+(1/4+z*(y i^2-1/4)) := by
      linarith [hz.2,mul_nonneg hz.1.le (sq_nonneg (y i))]
    have he : v i*(t+(1/4+z*(y i^2-1/4))) = y i^2-1/4 := div_mul_cancel₀ _ h.ne'
    unfold right b
    rw [sq, mul_div_assoc]
    change (y i^2-1/4)*v i = _
    linarith only [congrArg (fun a => a*v i) he]
  simp_rw [hr]
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  unfold M mean
  exact le_of_eq (by ring)


/-- Pure-state two-basis power bound, strict under a fourth-power gap. -/
theorem uncertainty (y : V) (hy : ∑ i, y i ^ 2 = 1) {r : ℝ} (hr : r ∈ Set.Ioo 1 2)
    (hm : (∑ i, (reflect y i ^ 2)^2) + (∑ i, (y i ^ 2)^2) < 5/4) :
    (∑ i, (reflect y i ^ 2)^r) + (∑ i, (y i ^ 2)^r) < 1+4*((1:ℝ)/4)^r := by
  let p := fun i => reflect y i^2
  let q := fun i => y i^2
  have hp : ∑ i, p i = 1 := (norm y).trans hy
  have hq : ∑ i, q i = 1 := hy
  change (∑ i, (p i)^2) + (∑ i, (q i)^2) < 5/4 at hm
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
  have hm' : 0 < ∑ i, w i*d i^2 := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,w,d,Matrix.cons_val_zero,
      Matrix.cons_val_two,Matrix.cons_val_one,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Matrix.cons_val_succ]
    have h (i) : p i*(1-p i)^2+(1-p i)*(-p i)^2 + -1*(q i-1/4)^2 =
        p i - (p i)^2 - (q i)^2 + 1/2*q i - 1/16 := by ring
    simp_rw [h]
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hp,hq]
    norm_num
    linarith
  have h := power_path w x d hr hx hd h0 hm' (by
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
  change (∑ i, p i^r) + (∑ i, q i^r) < _
  linarith
end EK.Four
