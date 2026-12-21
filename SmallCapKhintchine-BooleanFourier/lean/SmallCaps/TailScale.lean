import SmallCaps.TailRatio

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}
variable {p w d m s : ℝ}

/-! Work in p = 1/t and w = t^3 h. Retain inequalities, rather
than a choice of h, so both the upper and the flat lower case fit. -/

def cost (w : ℝ) := w^2/12
def boost (w : ℝ) := w+w^2/2
def lead (w : ℝ) := w-cost w
def nextTerm (w : ℝ) := boost w - cost w*w + cost w^2/2
def series (p w : ℝ) := 1+lead w*p^2+nextTerm w*p^4

structure Range (p w d m : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ 1/1000
  wp : 0 ≤ w
  wb : w ≤ 60
  dp : 0 ≤ d
  du : d ≤ cost w*p^2
  dl : cost w*p^2 ≤ d*(1+4/15*w^2*p^4)
  ml : 1-p^2 ≤ m
  mu : m ≤ 1-p^2+3*p^4
  m1 : m ≤ 1

theorem band_range (H : Band a t h) (hw : spacing t h ≤ 60) :
    Range t⁻¹ (spacing t h) (deficit a t) (mills t) := by
  have ht := H.tpos
  have hh := H.pos
  obtain ⟨hl,hu,hm⟩ := mills_bounds ht
  refine ⟨by positivity,?_,by unfold spacing; positivity,hw,H.dpos.le,?_,?_,?_,?_,hm⟩
  · rw [inv_le_iff_one_le_mul₀ ht]
    linarith only [H.large]
  · unfold cost spacing
    field_simp
    linarith only [H.lo]
  · unfold cost spacing
    field_simp
    linarith only [H.hi]
  · simpa only [inv_pow,one_div] using hl
  simpa only [inv_pow,one_div,div_eq_mul_inv,one_mul] using hu

theorem Range.p1 (H : Range p w d m) : p ≤ 1 := by linarith only [H.small]

theorem Range.mlow (H : Range p w d m) : 1/2 ≤ m := by
  linarith only [H.ml,pow_le_pow_left₀ H.pos.le H.small 2]

theorem Range.cbound (H : Range p w d m) : cost w ≤ 300 := by
  unfold cost
  linarith only [pow_le_pow_left₀ H.wp H.wb 2]

theorem Range.boostle (H : Range p w d m) : boost w ≤ 1860 := by
  unfold boost
  linarith only [H.wb,pow_le_pow_left₀ H.wp H.wb 2]

theorem Range.dsmall (H : Range p w d m) : d ≤ 300*p^2 :=
  H.du.trans (mul_le_mul_of_nonneg_right H.cbound (sq_nonneg p))

theorem Range.close (H : Range p w d m) : cost w*p^2-d ≤ 288000*p^6 := by
  have hd := H.dp
  have hm := mul_le_mul H.dsmall (pow_le_pow_left₀ H.wp H.wb 2) (sq_nonneg _) (by positivity)
  linarith only [H.dl,mul_le_mul_of_nonneg_right hm (show 0 ≤ p^4 by positivity)]

theorem Range.powers (H : Range p w d m) {i j : ℕ} (hij : i ≤ j) : p^j ≤ p^i :=
  pow_le_pow_of_le_one H.pos.le H.p1 hij

theorem adj_eq (ht : 0 < t) (h : ℝ) :
    adj t h = spacing t h*t⁻¹^2 + (spacing t h)^2/3*t⁻¹^4 := by
  unfold adj spacing
  field_simp

theorem shift_scaled (a : Vec n) (ht : 0 < t) :
    shift a t ≤ 2*deficit a t*t⁻¹^2 := by
  simpa only [inv_pow,div_eq_mul_inv] using shift_le a ht

end SmallCaps.GV

