import SmallCaps.InverseWave

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

def pot (o : Bool) (x : ℝ) :=
  if o then 1/(x*(x+1)^2) else 1/(x^2*(x+1))

theorem err_bound (o : Bool) (hx : 0 < x) :
    pot o x-pot o (x+2) ≤ 3*err o x ∧ err o x ≤ pot o x-pot o (x+2) := by
  cases o <;> simp only [pot,err,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

theorem bias_limit (o : Bool) (x : ℝ) :
    Tendsto (fun n : ℕ => bias o (x+2*n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => x+2*(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hh : Tendsto (fun n : ℕ => wave o (x+2*n)) atTop (𝓝 (π^2/2)) := by
    cases o
    · have he := ((sine_limit (x+1)).add (sine_limit (x-1))).div_const 2
      rw [show (π^2/2+π^2/2)/2 = π^2/2 by ring] at he
      apply he.congr'
      filter_upwards with n
      simp only [wave,Bool.false_eq_true,if_false]
      ring_nf
    exact sine_limit x
  have he := (((tendsto_const_nhds (x := π^2/2)).sub hh).sub
    ((tendsto_const_nhds (x := osc o x)).div_atTop ht)).const_mul (sign o)
  rw [sub_self,sub_zero,mul_zero] at he
  simpa only [bias,osc,cos_step_pi] using he

theorem pot_limit (o : Bool) (x : ℝ) :
    Tendsto (fun n : ℕ => pot o (x+2*n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => x+2*(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hp := tendsto_atTop_add_const_right _ (1:ℝ) ht
  cases o
  · exact (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      ((Switch.square_infty ht).atTop_mul_atTop₀ hp)
  exact (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (ht.atTop_mul_atTop₀ (Switch.square_infty hp))

theorem bias_bound (o : Bool) (hx : 0 < x) :
    osc o x * pot o x ≤ 3*bias o x ∧ bias o x ≤ osc o x * pot o x := by
  let f := fun n : ℕ => x+2*n
  have he (n : ℕ) : osc o (f n) = osc o x := by simp only [f,osc,cos_step_pi]
  have hh (n : ℕ) : f (n+1) = f n + 2 := by unfold f; push_cast; ring
  have hp (n : ℕ) : 0 < f n := by unfold f; positivity
  have h₁ : Antitone (fun n => 3*bias o (f n)-osc o x*pot o (f n)) := by
    apply antitone_nat_of_succ_le
    intro n
    have hb := bias_step o (hp n)
    rw [he] at hb
    rw [hh]
    linarith only [hb,mul_le_mul_of_nonneg_left (err_bound o (hp n)).1 (osc_bound o x).1]
  have h₂ : Antitone (fun n => osc o x*pot o (f n)-bias o (f n)) := by
    apply antitone_nat_of_succ_le
    intro n
    have hb := bias_step o (hp n)
    rw [he] at hb
    rw [hh]
    linarith only [hb,mul_le_mul_of_nonneg_left (err_bound o (hp n)).2 (osc_bound o x).1]
  have hm := (pot_limit o x).const_mul (osc o x)
  have ht := bias_limit o x
  constructor
  · simpa [f,sub_nonneg] using h₁.le_of_tendsto (((ht.const_mul 3).sub hm)) 0
  simpa [f,sub_nonneg] using h₂.le_of_tendsto (hm.sub ht) 0

end SmallCaps.QI

