import SmallCaps.GridLocal
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}

/-! The effective-width gamma curves for the two parities.
Convexity and the recurrence give a two-point estimate at zero. -/
def ratioLog (x : ℝ) := log x/2+log (Gamma x)-log (Gamma (x+1/2))
def J (q : ℝ) := if q=0 then 0 else ratioLog (1/(2*q))
def curve (o : Bool) (q : ℝ) := c₀*exp (-QI.sign o*J q)
def step (q : ℝ) := q/(1+2*q)
def after (q : ℝ) (m : ℕ) := q/(1+2*m*q)

theorem lg_mid (hx : 0 < x) : 0 ≤ ratioLog x := by
  have hh := convexOn_log_Gamma.2 (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show x+1 ∈ Set.Ioi (0:ℝ) from by exact add_pos hx zero_lt_one)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [Function.comp_apply,smul_eq_mul] at hh
  rw [show 1/2*x+1/2*(x+1)=x+1/2 by ring,Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne'] at hh
  unfold ratioLog
  linarith only [hh]

theorem lg_small (hx : 0 < x) : ratioLog x ≤ (1/(2*x))/2 := by
  have hh := lg_mid (show 0 < x+1/2 by positivity)
  unfold ratioLog at *
  rw [show x+1/2+1/2=x+1 by ring,Gamma_add_one hx.ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne'] at hh
  have ht := log_le_sub_one_of_pos (show 0 < (x+1/2)/x by positivity)
  rw [log_div (by positivity) hx.ne',show (x+1/2)/x-1=1/(2*x) by field_simp; ring] at ht
  linarith only [hh,ht]

theorem j_range (hx : 0 ≤ x) : 0 ≤ J x ∧ J x ≤ x/2 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,J]
  rw [J,if_neg h.ne']
  have hp : 0 < 1/(2*x) := by positivity
  exact ⟨lg_mid hp,(lg_small hp).trans (by field_simp; exact le_rfl)⟩

theorem ratio_step (hx : 0 < x) :
    ratioLog x-ratioLog (x+1)=log ((x+1/2)^2/(x*(x+1)))/2 := by
  have hp : 0 < x+1/2 := by positivity
  rw [ratioLog,ratioLog,Gamma_add_one hx.ne',show x+1+1/2=x+1/2+1 by ring,
    Gamma_add_one hp.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',
    log_mul hp.ne' (Gamma_pos_of_pos hp).ne',log_div (by positivity) (by positivity),
    log_mul hx.ne' (by positivity),log_pow]
  push_cast
  ring

theorem step_pos (hx : 0 < x) : 0 < step x := by unfold step; positivity

theorem j_step (hx : 0 ≤ x) : J x-J (step x)=log (1+x*step x)/2 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,step]
  rw [J,if_neg h.ne',J,if_neg (step_pos h).ne',
    show 1/(2*step x)=1/(2*x)+1 by unfold step; field_simp,ratio_step (by positivity)]
  congr 2
  unfold step
  field_simp
  ring

theorem step_eq (hx : 0 ≤ x) : x-step x=2*(x*step x) := by
  unfold step
  field_simp
  ring


theorem step_nn (hx : 0 ≤ x) : 0 ≤ step x := by unfold step; positivity

theorem step_le (hx : 0 ≤ x) : step x ≤ x :=
  sub_nonneg.mp (by rw [step_eq hx]; have := step_nn hx; positivity)

theorem step_mono (hx : 0 ≤ x) (h : x ≤ y) : step x ≤ step y := by
  have hy := hx.trans h
  unfold step
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

def slack (q : ℝ) := q/4-J q

theorem diff_log (hx : 0 ≤ x) (h : x ≤ y) (hu : y ≤ B) :
    0 ≤ (y-x)-(log (1+y)-log (1+x)) ∧
    (y-x)-(log (1+y)-log (1+x)) ≤ B*(y-x) := by
  have hy := hx.trans h
  have h1 := log_le_sub_one_of_pos (show 0 < (1+y)/(1+x) by positivity)
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h1
  have he : log (1+x) ≤ log (1+y) := log_le_log (by positivity) (by linarith only [h])
  have h2 := log_le_sub_one_of_pos (show 0 < (1+x)/(1+y) by positivity)
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at h2
  have hh : 0 ≤ (y-x)-(log (1+y)-log (1+x)) := by
    linarith only [h1,mul_nonneg hx (sub_nonneg.mpr he)]
  exact ⟨hh,by linarith only [h2,mul_nonneg hy hh,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h)]⟩

theorem step_gap (hx : 0 ≤ x) (h : x ≤ y) (hu : y ≤ B) :
    0 ≤ (slack y-slack x)-(slack (step y)-slack (step x)) ∧
    (slack y-slack x)-(slack (step y)-slack (step x)) ≤
      B^2/4*((y-x)-(step y-step x)) := by
  have hy := hx.trans h
  have he := diff_log (mul_nonneg hx (step_nn hx))
    (mul_le_mul h (step_mono hx h) (step_nn hx) hy)
    (show y*step y ≤ B^2 by
      rw [sq]
      exact mul_le_mul hu ((step_le hy).trans hu) (step_nn hy) (hy.trans hu))
  have hh : (y-x)-(step y-step x)=2*(y*step y-x*step x) := by
    linarith only [step_eq hx,step_eq hy]
  unfold slack
  rw [hh]
  constructor <;> linarith only [j_step hx,j_step hy,hh,he.1,he.2]

theorem after_zero (x : ℝ) : after x 0=x := by simp [after]

theorem after_step (hx : 0 ≤ x) (m : ℕ) : after x (m+1)=step (after x m) := by
  unfold after step
  push_cast
  field_simp
  ring

theorem after_nn (hx : 0 ≤ x) (m : ℕ) : 0 ≤ after x m := by unfold after; positivity

theorem after_le (hx : 0 ≤ x) (m : ℕ) : after x m ≤ x := by
  rw [after,div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

theorem after_mono (hx : 0 ≤ x) (h : x ≤ y) (m : ℕ) : after x m ≤ after y m := by
  have hy := hx.trans h
  unfold after
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

end SmallCaps.Grid

