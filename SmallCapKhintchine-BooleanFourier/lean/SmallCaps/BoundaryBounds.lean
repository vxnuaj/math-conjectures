import SmallCaps.BoundaryLaw

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

theorem coord_moment (w : Vec n) (i : Fin n) : |w i| ≤ moment w := by
  rw [← coeff_lin w i,coeff]
  apply (abs_mean _).trans
  apply E_le
  intro x
  rw [abs_mul]
  cases he : x i <;> simp [X,he]

theorem linear_direct (β : Fin n → ℕ) (w : Vec n) :
    2*|linearTerm β w| ≤ H β*moment w := by
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum,H,excess,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,← mul_assoc]
  apply mul_le_mul _ (coord_moment w i) (abs_nonneg _) (charge_nn _)
  let j := β i
  change 2*|(j:ℝ)^3-j| ≤ charge j
  by_cases he : j ≤ 1
  · interval_cases j <;> norm_num [charge]
  have hj : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  have hm : 0 ≤ (j:ℝ)^3-j := by
    rw [← (remainder_calc _).1]
    exact mul_nonneg (by positivity) (le_max_right _ _)
  rw [abs_of_nonneg hm,charge]
  linarith only [mul_nonneg (sub_nonneg.mpr hj) hm]

theorem Pattern.even_le (hp : Pattern β w) (h : ℝ) :
    4/3*H β+2*|H β^2-h|/H β ≤ tariff false β w h := by
  simp only [tariff,Bool.false_eq_true,if_false]
  apply add_le_add le_rfl
  have hl := zero_lt_one.trans_le hp.force
  rw [div_le_div_iff₀ hp.pos hl]
  linarith only [mul_le_mul_of_nonneg_left (linear_direct β w) (abs_nonneg (H β^2-h))]

theorem charge_three (hj : 3 ≤ j) : 72 ≤ charge j := by
  have he : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hs := pow_le_pow_left₀ (by norm_num) he 2
  rw [charge]
  linarith only [hs,mul_le_mul_of_nonneg_right hs (sq_nonneg (j:ℝ))]

theorem cheap_grid (hh : H β < 72) (i : Fin n) : β i ≤ 2 := by
  by_contra! hc
  exact hh.not_ge ((charge_three hc).trans (single_le_sum (f:=fun j => charge (β j))
    (fun _ _ => charge_nn _) (mem_univ i)))

theorem Pattern.gap₂ (hp : Pattern β w) : H β=12 ∨ 24 ≤ H β := by
  by_cases hh : H β < 24
  · have hz : H β=(∑ i, if β i=2 then (12:ℝ) else 0) := by
      unfold H excess
      refine sum_congr rfl fun i _ => ?_
      have h := cheap_grid (hh.trans (by norm_num)) i
      interval_cases β i <;> norm_num [charge]
    rw [← sum_filter,sum_const,nsmul_eq_mul] at hz
    have ht : (↑(univ.filter fun i => β i=2).card : ℝ)=1 := by
      have h1 : 0 < (↑(univ.filter fun i => β i=2).card : ℝ) := by linarith only [hp.pos,hz]
      have h2 : (↑(univ.filter fun i => β i=2).card : ℝ) < 2 := by linarith only [hh,hz]
      norm_cast at h1 h2 ⊢
      omega
    exact Or.inl (by linarith only [hz,ht])
  exact Or.inr (le_of_not_gt hh)

theorem Pattern.cheap (hp : Pattern β w) (hh : H β < 72) :
    linearTerm β w^2 ≤ 3*H β := by
  apply (sum_mul_sq_le_sq_mul_sq univ (fun i => (β i:ℝ)^3-(β i:ℝ)) w).trans
  have hu := hp.unit
  unfold normSq at hu
  rw [hu,mul_one,H,excess,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi := cheap_grid hh i
  interval_cases β i <;> norm_num [charge]

theorem Pattern.odd_le (hp : Pattern β w) (hh : H β < 72) (h : ℝ) :
    2/3*H β+h^2/(24*H β) ≤ tariff true β w h := by
  simp only [tariff,if_true]
  apply add_le_add le_rfl
  have ht := hp.nonzero
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hp.cheap hh])


def leverage (j : ℕ) : ℝ := (j:ℝ)^3-j

theorem lever_bounds (hj : 2 ≤ j) : 12 ≤ charge j ∧ 6 ≤ leverage j := by
  have hm : (2:ℝ) ≤ j := by exact_mod_cast hj
  have ht := pow_le_pow_left₀ (by norm_num) hm 2
  exact ⟨by linarith only [ht,charge_ge (show j≠1 by omega)],by
    rw [leverage]
    linarith only [hm,mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ j by positivity)]⟩

theorem boundary_spike (hj : 2 ≤ j) (o : Bool) (h : ℝ) :
    boundary o h ≤ if o then 2/3*charge j+h^2/(8*leverage j^2)
      else 4/3*charge j+|charge j^2-h|/leverage j := by
  have hh := lever_bounds hj
  have hl : linearTerm (spike 0 j) (axis 0)=leverage j := by
    simp [linearTerm,spike,axis,leverage]
  have hp : Pattern (spike 0 j) (axis 0) :=
    ⟨by rw [spike_H]; linarith only [hh.1],axis_norm _,by
      rw [hl,abs_of_pos (by linarith only [hh.2] : 0 < leverage j)]
      linarith only [hh.2]⟩
  simpa only [tariff,spike_H,hl,axis_moment,mul_one,abs_of_pos (by linarith only [hh.2] :
    0 < leverage j)] using hp.upper o h

theorem boundary_pair (hj : 2 ≤ j) (o : Bool) (h : ℝ) :
    boundary o h ≤ if o then 2/3*(2*charge j)+h^2/(16*leverage j^2)
      else 4/3*(2*charge j)+|(2*charge j)^2-h|/(2*leverage j) := by
  let d : Fin (lengthPair 0 0+2) → ℕ := fun _ => j
  have hh := lever_bounds hj
  have hc : H d=2*charge j := by simp [H,d,excess,lengthPair]
  have hl : linearTerm d (duo 0 0)=2*leverage j/√2 := by
    simp [d,linearTerm,duo,leverage,orient,Fin.sum_univ_succ]
    ring
  have hb : √(2:ℝ) ≤ 2 := by norm_num [sqrt_le_iff]
  have hp : Pattern d (duo 0 0) := by
    refine ⟨by rw [hc]; linarith only [hh.1],duo_unit _ _,?_⟩
    rw [hl]
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh.2,hb]
  apply (hp.upper o h).trans
  have he : 0 < leverage j := by linarith only [hh.2]
  rw [tariff,hc,hl,duo_moment,abs_of_pos (show 0 < 2*leverage j/√2 by positivity)]
  split
  · rw [div_pow,sq_sqrt (by norm_num)]
    exact le_of_eq (by ring)
  exact le_of_eq (by field_simp)

end SmallCaps.Grid

