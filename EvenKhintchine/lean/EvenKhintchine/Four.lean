import EvenKhintchine.Two
import EvenKhintchine.Pinch

noncomputable section
namespace EK.Four
open Finset

def had (a : V) : V := ![(a 0+a 1+a 2+a 3)/2, (a 0+a 1-a 2-a 3)/2,
    (a 0-a 1+a 2-a 3)/2, (a 0-a 1-a 2+a 3)/2]

@[local simp] private theorem hh2 (a : V) : had a 2 = (a 0-a 1+a 2-a 3)/2 := rfl
@[local simp] private theorem hh3 (a : V) : had a 3 = (a 0-a 1-a 2+a 3)/2 := rfl
@[local simp] private theorem hh0 (a : V) : had a 0 = (a 0+a 1+a 2+a 3)/2 := rfl
@[local simp] private theorem hh1 (a : V) : had a 1 = (a 0+a 1-a 2-a 3)/2 := rfl
theorem had_unit (a : V) (ha : ∑ i, a i ^ 2 = 1) : ∑ i, had a i ^ 2 = 1 := by
  rw [← ha]
  norm_num [Fin.sum_univ_four]
  ring

set_option maxHeartbeats 1500000 in
theorem collision (a : V) (ha : ∑ i, a i ^ 2 = 1) :
    (∑ i, (reflect (had a) i ^ 2)^2) + (∑ i, (had a i^2)^2) = 5/4 - defect a := by
  norm_num [Fin.sum_univ_four,refl_formula,defect] at ha ⊢
  have hh := congrArg (fun x : ℝ => x^2) ha
  linarith only [hh,ha]

private theorem split_sum {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ b, f b = (∑ b : Fin n → Bool, f (Fin.cons true b)) +
      (∑ b : Fin n → Bool, f (Fin.cons false b)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

set_option maxHeartbeats 2000000 in
theorem formula (a : V) (r : ℝ) :
    moment a (2*r) = (4:ℝ)^r/8 *
      ((∑ i, (reflect (had a) i ^ 2)^r) + (∑ i, (had a i^2)^r)) := by
  have he (x : ℝ) : |x|^(2*r) = (4:ℝ)^r*((x/2)^2)^r := by
    rw [← Real.mul_rpow (by norm_num) (sq_nonneg _),
      show 4*(x/2)^2 = |x|^2 by rw [sq_abs]; ring, ← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
  unfold moment
  simp_rw [he, ← mul_sum]
  simp only [split_sum]
  simp [value,sign,Fin.sum_univ_succ,refl_formula]
  ring_nf

theorem formula_flat {r : ℝ} (hr : 1 < r) :
    moment (flat 4) (2*r) = (4:ℝ)^r/8 * (1+4*((1:ℝ)/4)^r) := by
  rw [formula]
  have hs : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)] ; norm_num
  norm_num [flat,hs,refl_formula,Fin.sum_univ_four,Real.zero_rpow (show r ≠ 0 by linarith)]
  left; ring

end Four

theorem sharp_four (p : ℝ) (hp : 2 < p) (hq : p < 4) : Sharp 4 p := by
  intro a ha
  by_cases hf : IsFlat a
  · exact ⟨(flat_eq hf p).le, fun _ => hf, fun _ => flat_eq hf p⟩
  have hd : 0 < defect a := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Ne.symm (mt (defect_zero a).mp hf))
  have hlt : moment a p < moment (flat 4) p := by
    rw [show p = 2*(p/2) by ring, Four.formula, Four.formula_flat (by linarith)]
    exact mul_lt_mul_of_pos_left
      (Four.uncertainty _ (Four.had_unit a ha) ⟨by linarith,by linarith⟩
        (by rw [Four.collision a ha]; linarith)) (by positivity)
  exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hf h).elim⟩

end EK
