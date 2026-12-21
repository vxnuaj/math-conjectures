import EvenKhintchine.SimplexPhase
import EvenKhintchine.HilbertCases

noncomputable section
namespace EK.Tetrahedron
open Real Set Finset Simplex Cube Transition
variable {a : Fin 3 → ℝ} {p q : ℝ}

def embed (a : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(a 0 + a 1 + a 2)/2, (a 0 - a 1 - a 2)/2,
    (-a 0 + a 1 - a 2)/2, (-a 0 - a 1 + a 2)/2]

theorem feasible (ha : energy a = 1) : Feasible (embed a) := by
  constructor
  · simp [embed,Fin.sum_univ_four]; ring
  · simp [energy,embed,Fin.sum_univ_four,Fin.sum_univ_three] at ha ⊢
    linarith

theorem recover (a : Fin 3 → ℝ) (i : Fin 3) :
    a i = embed a 0 + embed a i.succ := by
  fin_cases i <;> norm_num [embed,Fin.succ,Fin.reduceFinMk,Fin.isValue] <;> ring_nf
  rfl

theorem embed_moment (a : Fin 3 → ℝ) (p : ℝ) :
    moment a p = (2:ℝ)^p/4 * powerSum p (embed a) := by
  have h (x : ℝ) : (2:ℝ)^p * |x/2|^p = |x|^p := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_rpow (by norm_num) (by positivity),
      mul_div_cancel₀ _ (by norm_num)]
  have h0 : a 0 + (a 1 + a 2) = a 0+a 1+a 2 := by ring
  have h1 : a 0 + (-a 1 + -a 2) = a 0-a 1-a 2 := by ring
  have h2 : -a 0 + (a 1 + -a 2) = -a 0+a 1-a 2 := by ring
  have h3 : -a 0 + (-a 1 + a 2) = -a 0-a 1+a 2 := by ring
  have g0 : -a 0 + (-a 1 + -a 2) = -(a 0+a 1+a 2) := by ring
  have g1 : -a 0 + (a 1 + a 2) = -(a 0-a 1-a 2) := by ring
  have g2 : a 0 + (-a 1 + a 2) = -(-a 0+a 1-a 2) := by ring
  have g3 : a 0 + (a 1 + -a 2) = -(-a 0-a 1+a 2) := by ring
  change avg (fun s => |value a s|^p) = _
  rw [avg_step,avg_step,avg_step,powerSum,div_mul_eq_mul_div,mul_sum]
  simp only [value_cons,sign,if_true,Bool.false_eq_true,if_false,mul_one,mul_neg]
  rw [Fin.sum_univ_four]
  change _ = ((2:ℝ)^p * |(a 0+a 1+a 2)/2|^p + (2:ℝ)^p * |(a 0-a 1-a 2)/2|^p +
    (2:ℝ)^p * |(-a 0+a 1-a 2)/2|^p + (2:ℝ)^p * |(-a 0-a 1+a 2)/2|^p)/4
  simp only [h]
  norm_num [avg,value,drop,Fin.reduceFinMk,Fin.isValue]
  simp only [h0,h1,h2,h3,g0,g1,g2,g3,abs_neg]
  ring

theorem image_flat : embed (flat 3) = -vertex 0 := by
  have hs : √(12:ℝ) = 2*√3 := by
    rw [show (12:ℝ)=4*3 by norm_num,sqrt_mul (by norm_num),sqrt_eq_iff_eq_sq
      (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤2) |>.mpr (by norm_num)]
  funext i
  fin_cases i <;> norm_num [embed,flat,vertex,hs] <;> ring

theorem image_pad : embed (pad (2:Fin 3)) = -pair 0 3 := by
  funext i
  fin_cases i <;> norm_num [embed,pad,pair, Fin.reduceFinMk,Fin.isValue,Fin.ext_iff] <;> ring

theorem triple_value (p : ℝ) :
    moment (flat 3) p = (2:ℝ)^p/4 * vertexValue 4 p := by
  rw [embed_moment,image_flat,powerSum_neg,vertex_power (by decide)]

theorem double_value (hp : 2 < p) :
    moment (flat 2) p = (2:ℝ)^p/4 * pairValue p := by
  rw [← pad_value (2:Fin 3),embed_moment,image_pad,powerSum_neg,
    pair_power (by decide) (by decide) hp]



theorem pad_if (ha : energy a = 1) (hs : ∀ i, |a i| = 0 ∨ |a i| = 1/√2) :
    IsPad a := by
  rw [energy,Fin.sum_univ_three,← sq_abs,← sq_abs (a 1),← sq_abs (a 2)] at ha
  rcases hs 0 with h0|h0 <;> rcases hs 1 with h1|h1 <;> rcases hs 2 with h2|h2 <;>
    norm_num [h0,h1,h2,div_pow,sq_sqrt] at ha
  · refine ⟨0,?_⟩
    intro i
    fin_cases i <;> norm_num [Fin.reduceFinMk,Fin.isValue,Fin.ext_iff,pad,h0,h1,h2]
    simpa using h2
  · refine ⟨1,?_⟩
    intro i
    fin_cases i <;> norm_num [Fin.reduceFinMk,Fin.isValue,Fin.ext_iff,pad,h0,h1,h2]
    simpa using h2
  · refine ⟨2,?_⟩
    intro i
    fin_cases i <;> norm_num [Fin.reduceFinMk,Fin.isValue,Fin.ext_iff,pad,h0,h1,h2]
    simpa using h2

theorem pair_preimage (ha : energy a = 1) (hs : PairForm (embed a)) : IsPad a := by
  obtain ⟨i,j,_,he⟩ := hs
  apply pad_if ha
  intro k
  have h : |a k| = |pair i j 0+pair i j k.succ| := by
    rw [recover a k]
    rcases he with he|he
    · rw [he]
    · rw [he,Pi.neg_apply,Pi.neg_apply,← neg_add,abs_neg]
  rw [h,pair,pair,← add_div,abs_div]
  have hz := k.succ_ne_zero
  rw [abs_of_nonneg (sqrt_nonneg _)]
  split_ifs <;> norm_num <;> grind only

theorem vertex_preimage (hs : VertexForm (embed a)) : IsFlat a := by
  obtain ⟨i,he⟩ := hs
  intro k
  have h : |a k| = |vertex i 0+vertex i k.succ| := by
    rw [recover a k]
    rcases he with he|he
    · rw [he]
    · rw [he,Pi.neg_apply,Pi.neg_apply,← neg_add,abs_neg]
  have hr : √(12:ℝ) = 2*√3 := by
    rw [show (12:ℝ)=4*3 by norm_num,sqrt_mul (by norm_num),sqrt_eq_iff_eq_sq
      (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤2) |>.mpr (by norm_num)]
  rw [h,vertex,vertex,← add_div,abs_div]
  have hz := k.succ_ne_zero
  rw [abs_of_nonneg (sqrt_nonneg _)]
  split_ifs <;> norm_num [hr] <;> ring_nf
  grind only

end EK.Tetrahedron
