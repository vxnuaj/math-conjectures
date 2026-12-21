import EvenKhintchine.RootFraction

noncomputable section
namespace EK.SqrtChord
open Real Minor
variable {x y z a b r : ℝ}

def lowY : ℝ := 2449/1000
def highY : ℝ := 245/100

private theorem lead_mono (ha : 0 < a) (hx : a ≤ x) : lead a ≤ lead x := by
  have hh (t : ℝ) (ht : 0 < t) : a^2/(a^2+t) ≤ x^2/(x^2+t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hx 2) ht.le]
  have h := hh 1 (by norm_num)
  have k := hh 15 (by norm_num)
  unfold lead coeff1 coeff2
  simp only [div_eq_mul_inv] at h k ⊢
  linarith only [h,k]

def upperDebt (a b z : ℝ) : ℝ :=
  coeff1 a*((z+b)*(z+highY)/(z^2+1)) +
    coeff2 a*((z+b)*(z+highY)/(z^2+15)) -
    lead a/b^2*combi a lowY z + 840*z^2/((z+a)*(z+2*a+lowY))

theorem debt_bound (ha : 0 < a) (hb : 0 ≤ lead a) (hx : a ≤ x) (hx' : x ≤ b)
    (hy : lowY ≤ y) (hy' : y ≤ highY) (hz : 0 < z) :
    debt x y z ≤ upperDebt a b z := by
  have hx0 := ha.trans_le hx
  have hb0 := hx0.trans_le hx'
  have h0 : 0 < lowY := by norm_num [lowY]
  have hy0 := h0.trans_le hy
  have h1 : coeff1 x ≤ coeff1 a := by
    unfold coeff1;gcongr
  have h2 : coeff2 x ≤ coeff2 a := by
    unfold coeff2;gcongr
  have h3 := lead_mono ha hx
  have h4 : 0 ≤ lead x := hb.trans h3
  have h5 : 0 ≤ coeff1 a := by unfold coeff1;positivity
  have h6 : 0 ≤ coeff2 a := by unfold coeff2;positivity
  have h7 : 0 ≤ coeff1 x := by unfold coeff1;positivity
  have h8 : 0 ≤ coeff2 x := by unfold coeff2;positivity
  have h9 : 0 < highY := by norm_num [highY]
  unfold debt upperDebt combi
  gcongr

def witness (a b r z : ℝ) :=
  let t := (z^2+15)*(z^2+1)
  let w := (z+a)*(z+2*a+lowY)
  let u := (z+b)*(z+highY)*(coeff1 a*(z^2+15)+coeff2 a*(z^2+1))
    - lead a/b^2*combi a lowY z*t
  60000*z^2*r*w*t-(z-a)^2*(u*w+840*z^2*t)

theorem witness_bound (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    (hw : 0 ≤ witness a b r z) :
    (z-a)^2*upperDebt a b z ≤ 60000*z^2*r := by
  have h0 : 0 < lowY := by norm_num [lowY]
  have h : 0 < (z+a)*(z+2*a+lowY)*((z^2+15)*(z^2+1)) := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ h
  refine hw.trans_eq ?_
  unfold witness upperDebt
  field_simp

def Check (a b r : ℝ) := ∀ t : ℝ, 0 ≤ t → 0 ≤ witness a b r (lowY+t)

theorem box (ha : 0 < a) (hb : 0 ≤ lead a) (hx : a ≤ x) (hx' : x ≤ b)
    (h : x < y) (h' : y < z) (hy : y^2 = 6) (hr : 0 ≤ r) (hw : Check a b r) :
    0 ≤ chord x y z (L (x^2)) (L (y^2)) (L (z^2)) -
      mass x y z * (14/1000) * tax x y z + mass x y z*r := by
  have hx0 := ha.trans_le hx
  have hb0 := hx0.trans_le hx'
  have hy0 := hx0.trans h
  have hz0 := hy0.trans h'
  have h1 : lowY ≤ y := by unfold lowY;nlinarith
  have h2 : y ≤ highY := by unfold highY;nlinarith
  have h3 := hw (z-lowY) (by linarith)
  rw [add_sub_cancel] at h3
  apply chord_pay hx0 h h' hy
  rcases le_total (debt x y z) 0 with hd|hd
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd).trans (by positivity)
  refine le_trans ?_ (witness_bound ha hb0 hz0 h3)
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    (debt_bound ha hb hx hx' h1 h2 hz0) hd (sq_nonneg _)

end EK.SqrtChord
