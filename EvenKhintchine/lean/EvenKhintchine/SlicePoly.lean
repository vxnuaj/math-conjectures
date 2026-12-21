import EvenKhintchine.SliceSupport

noncomputable section
namespace EK.Slice

def mix (q a b : ℝ) := (1-q)*a+q*b

def shortA (y : ℝ) := (-3070+4683*y+1208*y^2)/10000
def shortB (y : ℝ) := (3010+2192*y+414*y^2)/10000
def longA (y : ℝ) := (-8790000+3775400*y+4548000*y^2+258330*y^3-
  518270*y^4-28360*y^5+19805*y^6)/10000000
def longB (y : ℝ) := (1458000+2540400*y+1290700*y^2-87270*y^3-
  142240*y^4-690*y^5+5064*y^6)/10000000

def lowerPoly (large : Bool) := if large then longA else shortA
def upperPoly (large : Bool) := if large then longB else shortB
def poly (large : Bool) (q y : ℝ) := mix q (lowerPoly large y) (upperPoly large y)

theorem mix_mono {q a b c d : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix q a b ≤ mix q c d :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb hq)

theorem param {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ z : ℝ, 0 ≤ z ∧ x=(a+b*z)/(1+z) := by
  let z := (x-a)/(b-x)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.le)
  refine ⟨z,hz,(eq_div_iff (by positivity : (1:ℝ)+z ≠ 0)).mpr ?_⟩
  have h : z*(b-x) = x-a := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  linarith only [h]

end EK.Slice
