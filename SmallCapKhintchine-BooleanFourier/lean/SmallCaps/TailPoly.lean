import SmallCaps.TailShift

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}
variable {p w d m s : ℝ}

def enhance (p w : ℝ) := 1 + w*p^2 + boost w*p^4
def atten (p w : ℝ) := 1 - cost w*p^2 + (cost w*p^2)^2/2
def gross (p w m : ℝ) := m + w*p^2 + w^2/2*p^4

theorem enhance_pos (hp : 0 ≤ w) (p : ℝ) : 0 ≤ enhance p w := by unfold enhance boost; positivity

theorem boost_nn (hw : 0 ≤ w) : 0 ≤ boost w := by unfold boost; positivity
theorem cost_nn (w : ℝ) : 0 ≤ cost w := by unfold cost; positivity

theorem Range.enhance_le (H : Range p w d m) : enhance p w ≤ 2 := by
  have he := mul_le_mul H.wb (pow_le_pow_left₀ H.pos.le H.small 2) (sq_nonneg p) (by norm_num)
  have hf := mul_le_mul H.boostle (pow_le_pow_left₀ H.pos.le H.small 4)
    (by positivity) (by norm_num)
  unfold enhance
  linarith only [he,hf]

theorem Range.mills_cost (H : Range p w d m) :
    |gross p w m - enhance p w*m| ≤ 2040*p^6 := by
  have hm : |1-m-p^2| ≤ 3*p^4 := by
    rw [abs_le]
    constructor <;> linarith only [H.ml,H.mu,show 0 ≤ p^4 by positivity]
  have hn : |1-m| ≤ p^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr H.m1)]
    linarith only [H.ml]
  have hx := H.wp
  have hb := boost_nn hx
  have he : gross p w m - enhance p w*m =
      w*p^2*(1-m-p^2)+boost w*p^4*(1-m) := by unfold gross enhance boost; ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (boost w*p^4),abs_of_nonneg (show 0 ≤ w*p^2 by positivity),
    abs_of_nonneg (show 0 ≤ boost w*p^4 by positivity)]
  linarith only [mul_le_mul (mul_le_mul_of_nonneg_right H.wb (sq_nonneg p)) hm (abs_nonneg _) (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_right H.boostle (show 0 ≤ p^4 by positivity)) hn
      (abs_nonneg _) (by positivity)]

theorem exp_cubic (hx : 0 ≤ x) : 1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  let f := fun y : ℝ => exp (-y)-(1-y+y^2/2-y^3/6)
  have hd (y : ℝ) : HasDerivAt f (1-y+y^2/2-exp (-y)) y := by
    have h := hasDerivAt_id' y
    convert h.neg.exp.fun_sub (((h.const_sub 1).fun_add ((h.fun_pow 2).div_const 2)).fun_sub
      ((h.fun_pow 3).div_const 6)) using 1 <;> try rfl
    norm_num
    ring
  exact sub_nonneg.mp (from_zero (f := f) hd (by simp [f]) (fun _ h => sub_nonneg.mpr (exp_neg_upper h)) hx)

theorem Range.exp_cost (H : Range p w d m) :
    |exp (-d) - atten p w| ≤ 5000000*p^6 := by
  let z := cost w*p^2
  have hz : 0 ≤ z := H.dp.trans H.du
  have hz' : z ≤ 300*p^2 := mul_le_mul_of_nonneg_right H.cbound (sq_nonneg _)
  have hi : exp (-d)-exp (-z) ≤ z-d := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (d-z)) (exp_pos (-d)).le
    rw [← exp_add,show -d+(d-z) = -z by ring] at he
    linarith only [he,mul_le_of_le_one_left (sub_nonneg.mpr (show d ≤ z from H.du))
      (exp_le_one_iff.mpr (neg_nonpos.mpr H.dp))]
  change |exp (-d) - (1-z+z^2/2)| ≤ _
  rw [abs_le]
  have h₁ : d ≤ z := H.du
  have h₂ : z-d ≤ 288000*p^6 := H.close
  constructor
  · linarith only [exp_cubic hz,pow_le_pow_left₀ hz hz' 3,
      exp_le_exp.mpr (neg_le_neg h₁),show 0 ≤ p^6 by positivity]
  linarith only [hi,h₂,exp_neg_upper hz,show 0 ≤ p^6 by positivity]

theorem Range.poly_cost (H : Range p w d m) :
    |atten p w * enhance p w - series p w| ≤ 100000000*p^6 := by
  have hx := H.wp
  have hc := cost_nn w
  have hb := boost_nn hx
  have hk := pow_le_pow_left₀ hc H.cbound 2
  have h₁ := mul_le_mul H.cbound H.boostle hb (by norm_num)
  have h₂ := mul_le_mul hk H.wb hx (by norm_num)
  have h₃ := mul_le_mul hk H.boostle hb (by norm_num)
  have he : atten p w * enhance p w - series p w =
      cost w^2*w*p^6/2 + cost w^2*boost w*p^8/2 - cost w*boost w*p^6 := by
    unfold atten enhance series lead nextTerm
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (show 0 ≤ cost w^2*w*p^6/2 + cost w^2*boost w*p^8/2 by positivity),
    abs_of_nonneg (show 0 ≤ cost w*boost w*p^6 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ p^6 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ p^6 by positivity),
    mul_le_mul_of_nonneg_right h₃ (show 0 ≤ p^8 by positivity), H.powers (by decide : 6 ≤ 8),
    show 0 ≤ p^6 by positivity]

theorem Range.exp_poly (H : Range p w d m) :
    |exp (-d) * enhance p w - series p w| ≤ 110000000*p^6 := by
  apply (abs_sub_le _ (atten p w * enhance p w) _).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg (enhance_pos H.wp _)]
  linarith only [H.poly_cost,mul_le_mul H.exp_cost H.enhance_le
    (enhance_pos H.wp _) (by positivity)]

end SmallCaps.GV

