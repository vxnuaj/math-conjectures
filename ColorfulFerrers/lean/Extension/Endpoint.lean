import Extension.Uniform
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Layer

theorem exp_lower {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/2) : Real.exp (-2*z) ≤ 1-z := by
  rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*z)) (show 0 ≤ 1-z by linarith)]

theorem scale {x b : ℝ} {d : ℕ} (hb : 0 < b) (hx : 0 ≤ x) (h : x*b ≤ b^d) :
    (x / b^d)^(d+1) ≤ x / (b^d)^2 := by
  have z := pow_le_pow_left₀ (mul_nonneg hx hb.le) h d
  rw [mul_pow] at z
  have e := mul_le_mul_of_nonneg_left z (mul_nonneg hx (pow_nonneg hb.le d))
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),pow_succ x d,pow_succ (b^d) d]
  linarith only [e]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n)
variable [NeZero n] [Nontrivial I] (o : Point (V I n))

omit [DecidableEq J] [NeZero n] in
theorem count (h : Anti k) :
    (Fintype.card J : ℝ) * (2 * (n:ℝ)) ≤ (2*(n:ℝ))^Fintype.card I := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let g : J × Fin n → I → Fin n := fun x => update (k x.1) i x.2
  have inj : Injective g := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    have uv : u = v := by simpa [g] using congrFun e i
    have ab : a = b := by
      by_contra ne
      have eq (j) (m : j ≠ i) : k a j = k b j := by simpa [g,m] using congrFun e j
      obtain ⟨l,p⟩ := h a b ne
      obtain ⟨j,q⟩ := h b a (Ne.symm ne)
      have li : l = i := by by_contra z;exact p.ne (eq _ z).symm
      have ji : j = i := by by_contra z;exact q.ne (eq _ z)
      subst l;subst j;exact q.not_ge p.le
    rw [uv,ab]
  have b := Fintype.card_le_of_injective g inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at b
  have v : (2:ℝ) ≤ 2^Fintype.card I := le_self_pow₀ (by norm_num) (by exact Fintype.card_ne_zero)
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul v (by exact_mod_cast b) (by positivity) (by positivity)

def quotient := ratio (units I n) (family k) / Hbox (law I n) o univ (family k)

omit [DecidableEq I] [NeZero n] in
theorem half (hn : 2 ≤ n) : 1/((n:ℝ)^Fintype.card I)^2 ≤ 1/2 := by
  have h : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have l : (2:ℝ) ≤ (n:ℝ)^Fintype.card I :=
    h.trans (le_self_pow₀ (by linarith) Fintype.card_ne_zero)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem endpoint (h : Anti k) (hs : small k) (hn : 2 ≤ n) :
    0 < Hbox (law I n) o univ (family k) ∧
    Ample univ (repair k) ∧ edits (law I n) (family k) (repair k) = target k ∧
    (∀ T, Ample univ T → target k ≤ edits (law I n) (family k) T) ∧
    Real.exp (-2 * (Fintype.card J : ℝ) / ((n:ℝ)^Fintype.card I)^2) ≤ quotient k o ∧
    quotient k o ≤ Real.exp (-(target k)^(Fintype.card I+1)) := by
  have pos := positive_lines k o hs hn
  refine ⟨pos,repair_ok k,upper k h,lower k h,?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have bounds (j) := loss_bounds k hs j
  have hl (j) : 0 ≤ loss k j := (show 0 ≤ 1 / ((2*(n:ℝ))^Fintype.card I)^2 by positivity).trans (bounds j).1
  have hh (j) := (bounds j).2.trans (half (I := I) hn)
  unfold quotient
  rw [ratio_eq k o h pos]
  constructor
  · calc
      _ ≤ Real.exp (∑ j, -2 * loss k j) := by
        rw [Real.exp_le_exp]
        have l := sum_le_sum (s := univ) fun j _ => (bounds j).2
        rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div] at l
        rw [←mul_sum,mul_div_assoc]
        exact mul_le_mul_of_nonpos_left l (by norm_num)
      _ ≤ _ := by
        rw [Real.exp_sum]
        exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun j _ => exp_lower (hl j) (hh j))
  calc
    _ ≤ Real.exp (∑ j, -loss k j) := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun j _ => sub_nonneg.mpr ((hh j).trans (by norm_num)))
        (fun j _ => by linarith only [Real.add_one_le_exp (-loss k j)])
    _ ≤ _ := by
      rw [Real.exp_le_exp,sum_neg_distrib,neg_le_neg_iff]
      have l := sum_le_sum (s := univ) fun j _ => (bounds j).1
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div] at l
      exact (scale (by positivity) (by positivity) (count k h)).trans l
end Layer
end Ferrers.Stab
