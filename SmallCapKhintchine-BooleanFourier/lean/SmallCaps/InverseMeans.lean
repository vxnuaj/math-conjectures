import SmallCaps.InversePrimitive

noncomputable section
namespace SmallCaps.QI
open Real Finset Filter Topology MeasureTheory
variable {n k j m : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {d e w : Vec n}

theorem wave_split (y t : ℝ) :
    kernel false t*sin (y*t) = (sineWave (y+1) t+sineWave (y-1) t)/2 := by
  simp only [kernel,mirror,Bool.false_eq_true,if_false,pairWeight,sineWave,
    add_mul,sub_mul,one_mul,sin_add,sin_sub]
  ring

theorem wave_integrable (o : Bool) (y : ℝ) :
    IntervalIntegrable (fun t => kernel o t*sin (y*t)) volume 0 π := by
  cases o
  · simp_rw [wave_split]
    exact ((sineWave_integrable _).add (sineWave_integrable _)).div_const _
  rw [show kernel true = pairWeight by ext; simp [kernel,mirror]]
  exact sineWave_integrable y

theorem wave_integral (o : Bool) (y : ℝ) :
    (∫ t in (0:ℝ)..π, kernel o t*sin (y*t)) = wave o y := by
  cases o
  · simp_rw [wave_split]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add
      (sineWave_integrable _) (sineWave_integrable _)]
    rfl
  simp only [kernel,mirror,if_true,mul_one,pairWeight,sineWave,wave,sineIntegral]

theorem kernel_D (o : Bool) (d : Vec n) (t : ℝ) :
    kernel o t * cubeCosD d t = E fun x => -lin d x*(kernel o t*sin (lin d x*t)) := by
  rw [cubeCosD,← E_mul]
  congr 1
  funext x
  ring

theorem kernel_integrable (o : Bool) (d : Vec n) :
    IntervalIntegrable (fun t => kernel o t * cubeCosD d t) volume 0 π := by
  simp_rw [kernel_D]
  exact intervalIntegrable_E _ fun _ => (wave_integrable _ _).const_mul _

def mean (o : Bool) (d : Vec n) := E fun x => profile o (lin d x)
def defect (o : Bool) (d : Vec n) := E fun x => gap o (lin d x)

theorem defect_nonneg (o : Bool) (d : Vec n) : 0 ≤ defect o d := by
  rw [← E_const n 0]
  exact E_le fun _ => gap_nonneg _ _

theorem defect_eq (o : Bool) (d : Vec n) : defect o d = sign o*(moment d - mean o d) := by
  simp only [defect,gap,E_mul,E_sub,moment,mean]

theorem mean_eq (o : Bool) (d : Vec n) :
    mean o d = 2/π^2*(1-sign o*cubeCos d π -
      ∫ t in (0:ℝ)..π, kernel o t*cubeCosD d t) := by
  simp_rw [kernel_D]
  rw [interval_E (fun x t => -lin d x*(kernel o t*sin (lin d x*t)))
    (fun x => (wave_integrable _ _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul,wave_integral]
  rw [cubeCos,← E_mul,← E_const n 1,← E_sub,← E_sub,← E_mul]
  unfold mean
  congr 1
  funext x
  rw [profile,osc,mul_comm π]
  ring

theorem mean_compare {g : Vec k} (o : Bool) (H : Row d B) (G : Row g B) :
    |mean o d - mean o g| ≤ 4000000000000*B^2 := by
  let F := fun t => cubeCos d t - cubeCos g t
  let D := fun t => cubeCosD d t - cubeCosD g t
  have hd (t : ℝ) : HasDerivAt F (D t) t :=
    (cubeCos_deriv _ _).fun_sub (cubeCos_deriv _ _)
  have hc : Continuous D := (cubeCosD_cont _).sub (cubeCosD_cont _)
  have hi : IntervalIntegrable (fun t => kernel o t*D t) volume 0 π := by
    simp only [D,mul_sub]
    exact (kernel_integrable _ _).sub (kernel_integrable _ _)
  have hh := primitive H.pos hd hc (by simp [F,cubeCos_zero]) (by simp [D,cubeCosD_zero])
    hi (fun _ ht => weighted o H G ht)
  simp only [D,F,mul_sub] at hh
  rw [intervalIntegral.integral_sub (kernel_integrable _ _) (kernel_integrable _ _)] at hh
  rw [mean_eq,mean_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2/π^2)]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (show 2/π^2 ≤ 1 by rw [div_le_one (by positivity)]; nlinarith [pi_gt_three]))
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

end SmallCaps.QI

