import SmallCaps.Inverse
import SmallCaps.GrahamSine
import SmallCaps.SwitchExact
import SmallCaps.TailTaylor

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

/-! Osculating majorant and minorant, with one common recurrence.
The Boolean flag is true at odd contacts. -/
def sign (o : Bool) : ℝ := if o then -1 else 1
def osc (o : Bool) (y : ℝ) := 1-sign o*cos (π*y)
def wave (o : Bool) (y : ℝ) :=
  if o then sineIntegral y else (sineIntegral (y+1)+sineIntegral (y-1))/2
def profile (o : Bool) (y : ℝ) := 2/π^2*(osc o y+y*wave o y)
def gap (o : Bool) (y : ℝ) := sign o*(|y|-profile o y)

theorem sign_sq (o : Bool) : sign o ^ 2 = 1 := by cases o <;> norm_num [sign]
theorem abs_sign (o : Bool) : |sign o| = 1 := by cases o <;> norm_num [sign]

theorem osc_bound (o : Bool) (y : ℝ) : 0 ≤ osc o y ∧ osc o y ≤ 2 := by
  have he : |sign o * cos (π*y)| ≤ 1 := by
    rw [abs_mul,abs_sign,one_mul]
    exact abs_cos_le_one _
  unfold osc
  exact ⟨sub_nonneg.mpr (abs_le.mp he).2,by linarith only [(abs_le.mp he).1]⟩

theorem osc_neg (o : Bool) (y : ℝ) : osc o (-y) = osc o y := by simp [osc]
theorem osc_add (o : Bool) (y : ℝ) : osc o (y+2) = osc o y := by
  rw [osc,show π*(y+2)=π*y+2*π by ring,cos_add_two_pi]
  rfl

theorem wave_neg (o : Bool) (y : ℝ) : wave o (-y) = -wave o y := by
  cases o
  · simp only [wave,Bool.false_eq_true,if_false,show -y+1 = -(y-1) by ring,
      show -y-1 = -(y+1) by ring,GV.sine_antisymm]
    ring
  exact GV.sine_antisymm y

theorem gap_neg (o : Bool) (y : ℝ) : gap o (-y) = gap o y := by
  rw [gap,gap,abs_neg,profile,profile,osc_neg,wave_neg,neg_mul_neg]

theorem wave_even (hy : 0 < y) : wave false y = sineIntegral (y+1)-osc false y/y^2 := by
  have he := GV.lattice_step (by positivity : y/2 ≠ 0)
  rw [show 2*(y/2)=y by ring,GV.numerator,show 2*π*(y/2)=π*y by ring] at he
  simp only [wave,Bool.false_eq_true,if_false,osc,sign,one_mul]
  field_simp at he ⊢
  linarith only [he]

def err (o : Bool) (x : ℝ) :=
  if o then 2/(x*(x+1)^2*(x+2)) else 4/(x^2*(x+2)^2)

def bias (o : Bool) (x : ℝ) := sign o*(π^2/2 - wave o x - osc o x/x)

theorem bias_step (o : Bool) (hx : 0 < x) :
    bias o x - bias o (x+2) = osc o x * err o x := by
  rw [bias,bias,osc_add]
  cases o
  · have he := sine_step (show 0 ≤ x+1 by positivity)
    rw [show π*(x+1)=π*x+π by ring,cos_add_pi,show x+1+2=x+2+1 by ring,
      show x+1+1=x+2 by ring] at he
    rw [wave_even hx,wave_even (by positivity),osc_add]
    simp only [osc,err,sign,Bool.false_eq_true,if_false,one_mul]
    rw [show sineIntegral (x+2+1) = _ from sub_eq_iff_eq_add.mp he]
    field_simp
    ring
  have he := sine_step hx.le
  simp only [osc,wave,err,sign,if_true,neg_one_mul]
  rw [show sineIntegral (x+2) = _ from sub_eq_iff_eq_add.mp he]
  field_simp
  ring

end SmallCaps.QI

