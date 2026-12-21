import EvenKhintchine.Config

noncomputable section
namespace EK.Transition
open Real Finset
variable {m n : ℕ}

private theorem square_triangle (a b c : ℝ) : (a-b)^2 ≤ 2*(a-c)^2+2*(b-c)^2 := by
  linarith only [sq_nonneg (a+b-2*c)]

theorem cost_triangle (a b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    cost a b ≤ 2*cost a (flat n)+2*cost b (flat n) := by
  have h1 := sum_le_sum (s:=univ) fun i _ => square_triangle (a i^2) (b i^2) (flat n i^2)
  have h2 := sum_le_sum (s:=univ) fun i _ => square_triangle |a i| (b i) (flat n i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h1 h2
  unfold cost
  simp only [abs_of_nonneg (hb _)]
  have hh := div_le_div_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) n)
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,h1]

theorem pad_nonneg (j i : Fin (m+1)) : 0 ≤ pad j i := by unfold pad;split <;> positivity

theorem pad_unit (hm : 0 < m) (j : Fin (m+1)) : ∑ i, pad j i^2 = 1 := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [pad,if_true,Fin.succAbove_ne,ite_false,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,div_pow,sq_sqrt (Nat.cast_nonneg m),one_pow]
  field_simp
  norm_num

theorem pad_C (hm : 0 < m) (j : Fin (m+1)) :
    quartic (offset (pad j)) = (↑(m+1:ℕ):ℝ)/m := by
  rw [offset_quartic,defect_as_sum (by omega) _ (pad_unit hm j),Fin.sum_univ_succAbove _ j]
  simp only [pad,if_true,Fin.succAbove_ne,ite_false,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,div_pow,sq_sqrt (Nat.cast_nonneg m),one_pow]
  push_cast
  field_simp
  ring

namespace Config
variable (x : Config m)

theorem G_le (j : Fin (m+1)) : x.G ≤ (↑(m+1:ℕ):ℝ)^2 * cost x.v (pad j) :=
  mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ _)) (sq_nonneg _)

theorem GC (hm : 0 < m) : x.G ≤ 4*x.full.C + 8 := by
  let j : Fin (m+1) := 0
  have h := cost_triangle x.v _ (pad_nonneg j)
  have ht := flat_cost_le (pad j)
  rw [pad_C hm j] at ht
  have he : (↑(m+1:ℕ):ℝ)/m ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast;linarith
  have hf := x.FC
  unfold F at hf
  exact (x.G_le j).trans (by linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (↑(m+1:ℕ):ℝ)),ht,hf,he])

theorem near_cost (hm : 0 < m) (j : Fin (m+1)) :
    (↑(m+1:ℕ):ℝ)^2 * cost x.v (pad j) =
      ((↑(m+1:ℕ):ℝ)/m)^2 * ((x.near j).C + 2*(x.near j).e^2) +
        (↑(m+1:ℕ):ℝ)/m * (x.near j).w := by
  have h0 : (0:ℝ) < m := by positivity
  have hs : 0 < √m := by positivity
  have hw : (m:ℝ) * (∑ i,(|x.v i|-pad j i)^2) = (x.near j).w := by
    rw [Fin.sum_univ_succAbove _ j,mul_add,mul_sum,Pattern.w,add_comm]
    congr 1
    · rw [mass]
      apply sum_congr rfl
      intro i _
      simp only [near,pad,Fin.succAbove_ne,ite_false]
      rw [show √m*|x.v (j.succAbove i)|-1 = √m*(|x.v (j.succAbove i)|-1/√m) by field_simp,
        mul_pow,sq_sqrt h0.le]
    · simp [near,pad,mul_pow,sq_sqrt h0.le]
  have hq : (m:ℝ)^2 * (∑ i,(x.v i^2 - pad j i^2)^2) =
      (x.near j).C + 2*(x.near j).e^2 := by
    rw [Fin.sum_univ_succAbove _ j,mul_add,mul_sum,Pattern.C,add_comm,
      show quartic (x.near j).d - 2*(x.near j).e^2 + (x.near j).e^4 + 2*(x.near j).e^2 =
        quartic (x.near j).d + (x.near j).e^4 by ring]
    congr 1
    · rw [quartic]
      apply sum_congr rfl
      intro i _
      simp only [near,pad,Fin.succAbove_ne,ite_false,div_pow,sq_sqrt h0.le,one_pow]
      rw [← mul_pow,← mul_pow]
      congr 1
      let u := x.v (j.succAbove i)
      rw [show (√m*|u|-1)*(2+(√m*|u|-1)) = (√m)^2 * |u|^2 - 1 by ring,
        sq_sqrt h0.le,sq_abs]
      unfold u;field_simp
    · rw [show (x.near j).e^4 = ((x.near j).e^2)^2 by ring]
      simp [near,pad,mul_pow,sq_sqrt h0.le]
  rw [cost,← hw,← hq]
  field_simp

theorem G_near (hm : 0 < m) (j : Fin (m+1)) (hw : (x.near j).w ≤ 1) :
    x.G ≤ 50 * (x.near j).w := by
  refine (x.G_le j).trans ?_
  rw [x.near_cost hm j]
  have he : (↑(m+1:ℕ):ℝ)/m ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    push_cast;linarith
  have h1 := (x.near j).w_nn
  have h2 := (x.near j).w_e
  have h3 := (x.near j).C_upper hw
  have h4 : (x.near j).C + 2*(x.near j).e^2 ≤ 12*(x.near j).w := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg ((↑(m+1:ℕ):ℝ)/m))
  linarith only [h5,mul_le_mul_of_nonneg_right he h1,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) h1]
end Config
end EK.Transition
