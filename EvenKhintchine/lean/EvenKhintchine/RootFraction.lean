import EvenKhintchine.RootKernel

noncomputable section
namespace EK.SqrtChord
open Real Minor
variable {x y z k : ℝ}

def combi (x y z : ℝ) := (x+y)*z+x*y
def coeff1 (x : ℝ) := 1253*6/7/(x^2+1)
def coeff2 (x : ℝ) := 15*165*6/21/(x^2+15)
def lead (x : ℝ) := (coeff1 x+coeff2 x/15)*x^2-681
def debt (x y z : ℝ) :=
  coeff1 x * ((z+x)*(z+y)/(z^2+1)) + coeff2 x * ((z+x)*(z+y)/(z^2+15))
    - lead x/x^2 * combi x y z + 840*z^2/((z+x)*(z+2*x+y))

private theorem chord_fraction (hx : 0 < x) (h : x < y) (h' : y < z)
    (hy : y^2 = 6) (hk : 0 ≤ k) (w : ℝ) :
    chord x y z (w/(x^2+k)) (w/(y^2+k)) (w/(z^2+k)) =
    mass x y z * (z-x)^2/(6*z^2) * (w*6/(6+k)/(x^2+k)) *
      (combi x y z - k*((z+x)*(z+y)/(z^2+k))) := by
  have hy0 := hx.trans h
  have hz := hy0.trans h'
  have hzx : 0 < z-x := by linarith
  rw [← hy]
  unfold chord mass combi
  field_simp
  ring

theorem chord_identity (hx : 0 < x) (h : x < y) (h' : y < z) (hy : y^2 = 6) :
    chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z =
      -(mass x y z * (z-x)^2/(60000*z^2)) * debt x y z := by
  have hy0 := hx.trans h
  have hz := hy0.trans h'
  have h1 := chord_fraction hx h h' hy (show (0:ℝ) ≤ 1 by norm_num) 1253
  have h2 := chord_fraction hx h h' hy (show (0:ℝ) ≤ 15 by norm_num) 165
  have h3 := chord_fraction hx h h' hy (show (0:ℝ) ≤ 0 by norm_num) 681
  simp only [add_zero,zero_mul,sub_zero] at h3
  have h4 : lead x/x^2 = coeff1 x + coeff2 x/15 -681/x^2 := by
    unfold lead;field_simp
  have h5 : 840*z^2/((z+x)*(z+2*x+y)) * ((z-x)^2/(60000*z^2)) =
      14/1000*tax x y z := by
    unfold tax;field_simp
    ring
  unfold debt
  rw [h4]
  unfold chord L coeff1 coeff2 at *
  simp only [div_eq_mul_inv,mul_inv] at h1 h2 h3 h5 ⊢
  linarith only [h1,h2,h3,congrArg (fun t => mass x y z*t) h5]

theorem chord_pay {r : ℝ} (hx : 0 < x) (h : x < y) (h' : y < z) (hy : y^2 = 6)
    (hp : (z-x)^2 * debt x y z ≤ 60000*z^2*r) :
    0 ≤ chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z + mass x y z*r := by
  have hz := hx.trans (h.trans h')
  have hm : 0 ≤ mass x y z :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [chord_identity hx h h' hy,neg_mul,neg_add_eq_sub,sub_nonneg,
    mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hp]

end EK.SqrtChord
