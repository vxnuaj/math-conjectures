import SmallCaps.GrahamTilt
import SmallCaps.DimensionTilt

noncomputable section
namespace SmallCaps.GV
open Real Finset MeasureTheory Filter Topology
variable {x y t v u α b : ℝ} {n : ℕ}
open SmallCaps.Tilt
open Complex (I)
variable {h : ℝ} {a : Vec n}

/-! The spacing can be enlarged slightly from the value suggested by
the tilt loss. The rational truncation is needed in the presence of a
few unusually large coordinates. -/

def truncSq (t x : ℝ) := x^2/(1 + 4/15 * (t*x)^2)

theorem trunc_loss (a : Vec n) (t : ℝ) :
    t^4 * (∑ i, a i^2 * truncSq t (a i)) ≤ 12 * deficit a t := by
  rw [deficit,mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  apply le_trans _ (mul_le_mul_of_nonneg_left (loss_rational (t*a i)) (by norm_num : (0:ℝ) ≤ 12))
  exact le_of_eq (by unfold truncSq denom; field_simp; ring)

structure Band (a : Vec n) (t h : ℝ) : Prop where
  unit : normSq a = 1
  large : 1000 ≤ t
  bound : deficit a t ≤ 100
  pos : 0 < h
  lo : 12 * deficit a t ≤ t^4*h^2
  hi : t^4*h^2 ≤ 12 * deficit a t * (1 + 4/15 * (t*h)^2)
  avg : ∑ i, a i^2 * truncSq t (a i) ≤ truncSq t h

theorem band_exists (ha : normSq a = 1) (ht : 1000 ≤ t) (hd : deficit a t ≤ 100) :
    ∃ h, Band a t h := by
  have ht' : 0 < t := by linarith
  have he := deficit_pos ha ht'
  have hp : 0 < t^4 - (16/5)*deficit a t*t^2 := by
    rw [show t^4 - (16/5)*deficit a t*t^2 = (t^2 - (16/5)*deficit a t)*t^2 by ring]
    exact mul_pos (by nlinarith only [hd,ht]) (by positivity)
  let h := √(12*deficit a t / (t^4 - (16/5)*deficit a t*t^2))
  have hh : 0 < h := by unfold h; positivity
  have heq : t^4*h^2 = 12 * deficit a t * (1 + 4/15 * (t*h)^2) := by
    have hs := sq_sqrt (show 0 ≤ 12*deficit a t / (t^4 - (16/5)*deficit a t*t^2) by positivity)
    change h^2 = _ at hs
    linarith only [(eq_div_iff hp.ne').mp hs]
  refine ⟨h,ha,ht,hd,hh,?_,heq.le,?_⟩
  · rw [heq]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith)
  apply le_of_mul_le_mul_left _ (pow_pos ht' 4)
  apply (trunc_loss a t).trans
  unfold truncSq
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact heq.ge

theorem band_flat (hn : 0 < n) (ht : 1000 ≤ t) (hd : deficit (equalRow n) t ≤ 100) :
    Band (equalRow n) t (1/√n) := by
  have ha := equalRow_unit hn
  have hh : 0 < (1:ℝ)/√n := by positivity
  have heq : ∑ i, equalRow n i^2 * truncSq t (equalRow n i) = truncSq t (1/√n) := by
    change ∑ i, equalRow n i^2 * truncSq t (1/√n) = _
    rw [← sum_mul,← normSq,ha,one_mul]
  refine ⟨ha,ht,hd,hh,?_,?_,heq.le⟩
  · have H := deficit_fourth (equalRow n) t
    rw [equalRow_fourth hn] at H
    rw [div_pow,one_pow,sq_sqrt (by positivity)]
    linarith only [H]
  have H := trunc_loss (equalRow n) t
  rw [heq,truncSq,← mul_div_assoc,div_le_iff₀ (by positivity)] at H
  exact H

theorem Band.tpos (H : Band a t h) : 0 < t := by linarith only [H.large]
theorem Band.dpos (H : Band a t h) : 0 < deficit a t := deficit_pos H.unit H.tpos

theorem Band.size (H : Band a t h) : t^4*h^2 ≤ 13*deficit a t := by
  have ht : 1000000 ≤ t^2 := by nlinarith only [H.large]
  have hm : 1000000*(t*h)^2 ≤ t^4*h^2 := by
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (t*h))]
  linarith only [H.hi,hm,mul_le_mul_of_nonneg_right H.bound (sq_nonneg (t*h)),sq_nonneg (t*h)]

theorem Band.th (H : Band a t h) : t*h ≤ 1/20 := by
  have ht : 1000000 ≤ t^2 := by nlinarith only [H.large]
  have hm : 1000000*(t*h)^2 ≤ t^4*h^2 := by
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (t*h))]
  nlinarith only [H.bound,H.size,hm]

theorem Band.rle (H : Band a t h) : lost a t ≤ 1/10 := by
  have ht : 1000000 ≤ t^2 := by nlinarith only [H.large]
  linarith only [H.bound,deficit_bound a t,mul_le_mul_of_nonneg_right ht (lost_nonneg a t)]

theorem Band.qscale (H : Band a t h) : t^4 * fourth a ≤ 14424 * deficit a t := by
  have hi := deficit_bound a t
  have hr := mul_nonneg (sq_nonneg t) (lost_nonneg a t)
  apply (fourth_scale a t).trans
  linarith only [hi,mul_le_mul_of_nonneg_right (show t^2 * lost a t ≤ 1200 by
    linarith only [hi,H.bound]) hr]

theorem Band.qle (H : Band a t h) : fourth a ≤ 1202*h^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos H.tpos 4)
  linarith only [H.qscale,H.lo]

theorem Band.coord (H : Band a t h) (i : Fin n) : |t*a i| ≤ 40 := by
  have hi : a i^4 ≤ fourth a := single_le_sum (f := fun j => a j^4)
    (fun _ _ => by positivity) (mem_univ i)
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num)
  rw [pow_abs,abs_of_nonneg (by positivity : 0 ≤ (t*a i)^4)]
  linarith only [H.qscale,H.bound,mul_le_mul_of_nonneg_left hi (show 0 ≤ t^4 by positivity)]

end SmallCaps.GV

