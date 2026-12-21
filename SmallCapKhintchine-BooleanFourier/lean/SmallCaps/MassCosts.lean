import SmallCaps.MassShift

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

/-- Normalizations for the upper envelope and the lower envelope approached
from the left. At an even anchor approached from the right the constant is 4/3. -/
def oddRoot : ℝ := (9/32:ℝ)^((10:ℝ)⁻¹)
def evenRoot : ℝ := (3/20:ℝ)^((8:ℝ)⁻¹)
def oddCost := 10/9*oddRoot^4
def evenCost := 16/3*evenRoot^5

theorem oddRoot_pos : 0 < oddRoot := by unfold oddRoot; positivity
theorem evenRoot_pos : 0 < evenRoot := by unfold evenRoot; positivity
theorem oddCost_pos : 0 < oddCost := by unfold oddCost oddRoot; positivity
theorem evenCost_pos : 0 < evenCost := by unfold evenCost evenRoot; positivity

theorem oddRoot_pow : oddRoot^10=9/32 := by
  simpa [oddRoot] using rpow_inv_natCast_pow (show 0 ≤ (9/32:ℝ) by norm_num)
    (show (10:ℕ) ≠ 0 by decide)
theorem evenRoot_pow : evenRoot^8=3/20 := by
  simpa [evenRoot] using rpow_inv_natCast_pow (show 0 ≤ (3/20:ℝ) by norm_num)
    (show (8:ℕ) ≠ 0 by decide)
theorem oddCost_pow : oddCost^5=3125/23328 := by
  rw [oddCost,mul_pow,← pow_mul,show 4*5=10*2 by rfl,pow_mul,oddRoot_pow]
  norm_num
theorem evenCost_pow : evenCost^8=4194304/84375 := by
  rw [evenCost,mul_pow,← pow_mul,show 5*8=8*5 by rfl,pow_mul,evenRoot_pow]
  norm_num

theorem odd_opt (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : c^4 ≤ u^3*v^2)
    (hz : z ≤ 1) (he : z ≤ 4*|c|) :
    oddCost*z ≤ 2/3*u+2*v := by
  have hp := oddCost_pos
  rcases le_or_gt z 0 with hm|hm
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le hm).trans (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,oddCost_pow]
  have ht : z^5 ≤ 4^4*(u^3*v^2) := by
    have h := pow_le_pow_left₀ hm.le he 4
    rw [mul_pow,Even.pow_abs (by decide : Even (4:ℕ))] at h
    exact (pow_le_pow_of_le_one hm.le hz (by decide : 4 ≤ 5)).trans
      (h.trans (mul_le_mul_of_nonneg_left hc (by norm_num)))
  have hh : 0 ≤ (2*u-9*v)^2*(3*u^3+72*u^2*v+76*u*v^2+36*v^3) := by positivity
  linarith only [ht,hh]

theorem even_young (hv : 0 ≤ v) (hc : c^4 ≤ 2*u^3*v^4) :
    evenCost*c ≤ (1+u^2)*v := by
  have hp := evenCost_pos
  rcases le_or_gt c 0 with hm|hm
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le hm).trans (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,evenCost_pow,mul_pow]
  have hh : 0 ≤ (5*u^2-3)^2*(3375*u^12+31050*u^10+130545*u^8+334476*u^6+
      590625*u^4+106250*u^2+9375)*v^8 := by positivity
  have ht := pow_le_pow_left₀ (show 0 ≤ c^4 by positivity) hc 2
  linarith only [hh,ht]

theorem even_opt (hv : 0 ≤ v) (hc : c^4 ≤ 2*u^3*v^4)
    (hz : z ≤ 1) (he : z ≤ 4*c-u^2) : evenCost*z ≤ 4*v := by
  have hp := evenCost_pos
  rcases le_or_gt evenCost (4*v) with hl|hl
  · exact (mul_le_of_le_one_right hp.le hz).trans hl
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_right hl.le (sq_nonneg u),even_young hv hc]

end SmallCaps.Grid

