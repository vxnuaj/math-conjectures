import SmallCaps.GridChord

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

def logSlope (x y : ℝ) := if x=y then (1:ℝ)/4 else (J x-J y)/(x-y)
def expSlope (x y : ℝ) := if x=y then exp x else (exp x-exp y)/(x-y)
def slope (o : Bool) (x y : ℝ) :=
  c₀*expSlope (-QI.sign o*J x) (-QI.sign o*J y)*(-QI.sign o)*logSlope x y

theorem logSlope_eq (x y : ℝ) : logSlope x y*(x-y) = J x-J y := by
  unfold logSlope
  split
  · rename_i h; simp [h]
  rename_i h
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem expSlope_eq (x y : ℝ) : expSlope x y*(x-y) = exp x-exp y := by
  unfold expSlope
  split
  · rename_i h; simp [h]
  rename_i h
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem slope_eq (o : Bool) (x y : ℝ) : slope o x y*(x-y) = curve o x-curve o y := by
  rw [slope,curve,curve,mul_assoc _ (logSlope _ _),logSlope_eq,mul_assoc _ (-QI.sign _),
    mul_sub (-QI.sign _),mul_assoc c₀,expSlope_eq,mul_sub]

theorem logSlope_bound (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |logSlope x y-1/4| ≤ (x+y)^2/4 := by
  by_cases h : x=y
  · rw [logSlope,if_pos h,sub_self,abs_zero]
    positivity
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr h))
  rw [← abs_mul,sub_mul,logSlope_eq,one_div,inv_mul_eq_div]
  exact j_diff hx hy

theorem lower_exp (x y : ℝ) : exp y*(x-y) ≤ exp x-exp y := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,sub_add_cancel] at h
  linarith only [h]

theorem expSlope_range (x y : ℝ) :
    min (exp x) (exp y) ≤ expSlope x y ∧ expSlope x y ≤ max (exp x) (exp y) := by
  unfold expSlope
  rcases lt_trichotomy x y with h|h|h
  · rw [if_neg h.ne,min_eq_left (exp_le_exp.mpr h.le),max_eq_right (exp_le_exp.mpr h.le),
      le_div_iff_of_neg (sub_neg.mpr h),div_le_iff_of_neg (sub_neg.mpr h)]
    exact ⟨by linarith only [lower_exp y x],lower_exp _ _⟩
  · simp [h]
  rw [if_neg h.ne',min_eq_right (exp_le_exp.mpr h.le),max_eq_left (exp_le_exp.mpr h.le),
    le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  exact ⟨lower_exp _ _,by linarith only [lower_exp y x]⟩

theorem expSlope_lim (hx : Tendsto yₙ F (𝓝 0)) (hy : Tendsto zₙ F (𝓝 0)) :
    Tendsto (fun i => expSlope (yₙ i) (zₙ i)) F (𝓝 1) := by
  have h1 := hx.rexp.min hy.rexp
  have h2 := hx.rexp.max hy.rexp
  rw [min_self,exp_zero] at h1
  rw [max_self,exp_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun i => (expSlope_range _ _).1)
    (fun i => (expSlope_range _ _).2)

theorem logSlope_lim (hx : Tendsto yₙ F (𝓝 0)) (hy : Tendsto zₙ F (𝓝 0))
    (hn : ∀ᶠ i in F, 0 ≤ yₙ i) (hm : ∀ᶠ i in F, 0 ≤ zₙ i) :
    Tendsto (fun i => logSlope (yₙ i) (zₙ i)) F (𝓝 (1/4)) := by
  have h := ((hx.add hy).pow 2).div_const 4
  norm_num at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [hn,hm] with i hi hj
  rw [Real.norm_eq_abs]
  exact logSlope_bound hi hj

theorem slope_lim (o : Bool) (hx : Tendsto yₙ F (𝓝 0)) (hy : Tendsto zₙ F (𝓝 0))
    (hn : ∀ᶠ i in F, 0 ≤ yₙ i) (hm : ∀ᶠ i in F, 0 ≤ zₙ i) :
    Tendsto (fun i => slope o (yₙ i) (zₙ i)) F (𝓝 (-QI.sign o*c₀/4)) := by
  have h1 := (j_lim hx hn).const_mul (-QI.sign o)
  have h2 := (j_lim hy hm).const_mul (-QI.sign o)
  rw [mul_zero] at h1 h2
  have he := (((expSlope_lim h1 h2).const_mul c₀).mul_const (-QI.sign o)).mul
    (logSlope_lim hx hy hn hm)
  rw [show c₀*1*(-QI.sign o)*(1/4)= -QI.sign o*c₀/4 by ring] at he
  exact he

end SmallCaps.Grid

