import SmallCaps.MassDual

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

def remainderWeight (j : ℕ) := max ((j:ℝ)^2-1) 0

theorem remainder_calc (j : ℕ) :
    (j:ℝ)*remainderWeight j = (j:ℝ)^3-j ∧
    (j:ℝ)^2*remainderWeight j = charge j ∧
    remainderWeight j^2 ≤ charge j := by
  rcases j with _|j
  · norm_num [remainderWeight,charge]
  have ht : (1:ℝ) ≤ j.succ := by exact_mod_cast Nat.succ_pos j
  have ht' : 1 ≤ (j.succ:ℝ)^2 := one_le_pow₀ ht
  rw [remainderWeight,max_eq_left (by linarith : 0 ≤ (j.succ:ℝ)^2-1),charge]
  exact ⟨by ring,by ring,by linarith only [ht']⟩

def linearTerm (β : Fin n → ℕ) (w : Vec n) :=
  ∑ i, ((β i:ℝ)^3-(β i:ℝ))*w i

theorem linear_fourth (β : Fin n → ℕ) (w : Vec n) :
    linearTerm β w^4 ≤ H β^3*fourth w := by
  let r (i : Fin n) := remainderWeight (β i)
  have hr (i : Fin n) : 0 ≤ r i := le_max_right _ _
  have hs := sum_mul_sq_le_sq_mul_sq univ
    (fun i => (β i:ℝ)*√(r i)) (fun i => √(r i)*w i)
  have he (i : Fin n) : (β i:ℝ)*√(r i)*(√(r i)*w i)=((β i:ℝ)^3-β i)*w i := by
    rw [← mul_assoc,mul_assoc (β i:ℝ),← sq,sq_sqrt (hr i),(remainder_calc _).1]
  have hf (i : Fin n) : ((β i:ℝ)*√(r i))^2=charge (β i) := by
    rw [mul_pow,sq_sqrt (hr i),(remainder_calc _).2.1]
  have hg (i : Fin n) : (√(r i)*w i)^2=r i*w i^2 := by rw [mul_pow,sq_sqrt (hr i)]
  simp_rw [he,hf,hg] at hs
  have ht : (∑ i, r i*w i^2)^2 ≤ H β*fourth w := by
    apply (sum_mul_sq_le_sq_mul_sq univ r (fun i => w i^2)).trans
    simp_rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum fun i _ => (remainder_calc (β i)).2.2) (show 0 ≤ fourth w by unfold fourth; positivity)
  rw [show 4=2*2 by rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) hs 2).trans
  rw [mul_pow]
  change H β^2*_ ≤ _
  rw [show H β^3*fourth w=H β^2*(H β*fourth w) by ring]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem dir_fourth (hw : normSq w ≤ 1) : fourth w ≤ 1 := by
  apply le_trans _ hw
  exact sum_le_sum fun i _ => by
    rw [show 4=2*2 by rfl,pow_mul,sq (w i^2)]
    have h := pow_le_pow_left₀ (abs_nonneg (w i)) (unit_coord hw i) 2
    rw [sq_abs,one_pow] at h
    exact mul_le_of_le_one_right (sq_nonneg _) h

theorem linear_odd (β : Fin n → ℕ) (hw : normSq w ≤ 1) :
    linearTerm β w^4 ≤ H β^3 :=
  (linear_fourth β w).trans (mul_le_of_le_one_right
    (pow_nonneg (H_nn _) _) (dir_fourth hw))

theorem linear_even (β : Fin n → ℕ) (w : Vec n) :
    linearTerm β w^4 ≤ 2*H β^3*moment w^4 := by
  rw [show 2*H β^3*moment w^4=H β^3*(2*moment w^4) by ring]
  exact (linear_fourth β w).trans (mul_le_mul_of_nonneg_left
    (fourth_dual w) (pow_nonneg (H_nn _) _))

end SmallCaps.Grid

