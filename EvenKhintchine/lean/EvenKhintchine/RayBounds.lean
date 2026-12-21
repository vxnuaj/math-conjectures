import EvenKhintchine.Periods
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

noncomputable section
namespace EK.Transition
open MeasureTheory Real Set
variable {m j k l : ℕ} {z p q C x : ℝ} {f g : ℝ → ℝ}

def seriesDom (k : ℕ) := ((k:ℝ)+1)^(-3/2:ℝ)
def budget := 96 * ∑' k, seriesDom k

theorem dom_sum : Summable seriesDom := by
  unfold seriesDom
  simpa using (summable_nat_add_iff 1).mpr
    (summable_nat_rpow.mpr (by norm_num : (-3:ℝ)/2 < -1))

theorem dom_nn (k : ℕ) : 0 ≤ seriesDom k := by unfold seriesDom;positivity

theorem budget_nn : 0 ≤ budget := by
  unfold budget;exact mul_nonneg (by norm_num) (tsum_nonneg dom_nn)

theorem dom_le (h : (k:ℝ)+1 ≤ x) : x^(-3/2:ℝ) ≤ seriesDom k :=
  rpow_le_rpow_of_nonpos (by positivity) h (by norm_num)

theorem cell_dom (m k : ℕ) (hg : IntegrableOn g (lobe k))
    (h : ∀ u ∈ lobe k, |f u| ≤ C * g u) : |cell m k f| ≤ C * cell m k g := by
  unfold cell
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_left_comm C,← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [← norm_eq_abs]
  apply norm_integral_le_of_norm_le (hg.integrable.const_mul C)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [norm_eq_abs];exact h u hu

structure Packed (m : ℕ) (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  bound : ∀ x, |g x| ≤ 1
  block : ∀ k, cell m k (fun x => |g x|) ≤ 96

theorem packed_power (hm : m ≤ 9*l) (hl : 0 < l) (hz : z ∈ Icc (1/2:ℝ) 2) :
    Packed m (power l z) := by
  refine ⟨power_cont ..,power_le _ _,fun k => ?_⟩
  have h (x) : |power l z x| = power l z x := abs_of_nonneg (by unfold power;positivity)
  simp only [h]
  exact cell_power hm hl hz k

theorem packed_signed (hm : 0 < m) : Packed m (signed m) := by
  refine ⟨signed_cont _,signed_abs _,fun k => ?_⟩
  have hh := cell_power (show m ≤ 9*m by omega) hm (by norm_num : (1:ℝ) ∈ Icc (1/2:ℝ) 2) k
  unfold power at hh
  simpa [signed,abs_pow] using hh

theorem packed_P (a : Pattern m) (h : 512*a.w + 8 ≤ (m:ℝ)) :
    Packed m a.P := ⟨a.P_cont,a.P_abs,a.P_cell h⟩

theorem Packed.block_int (hg : Packed m g) (k : ℕ) :
    IntegrableOn (fun u => |g u|) (lobe k) :=
  hg.cont.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem Packed.ray_le (hg : Packed m g) (hf : IntegrableOn f (Ioi (edge j)))
    (hC : 0 ≤ C) (h : ∀ x, edge j < x → |f x| ≤ C * x^(-3/2:ℝ) * |g x|) :
    |ray m j f| ≤ C * budget := by
  unfold budget
  rw [← norm_eq_abs]
  apply (ray_sum m j hf).norm_le_of_bounded
    ((dom_sum.hasSum.mul_left 96).mul_left C)
  intro k
  rw [norm_eq_abs,show C * (96 * seriesDom k) = C * seriesDom k * 96 by ring]
  refine (cell_dom m _ (hg.block_int _) (C:=C*seriesDom k) ?_).trans
    (mul_le_mul_of_nonneg_left (hg.block _) (mul_nonneg hC (dom_nn _)))
  intro u hu
  have hh : (k:ℝ)+1 ≤ u := le_trans (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) j])
    (lobe_mem hu).1
  exact (h u ((edge_mono (Nat.le_add_right ..)).trans_lt hu.1)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dom_le hh) hC) (abs_nonneg _))

theorem wt_dom (hp : 2 ≤ p) (hx : 1 ≤ x) :
    Minor.wt p x ≤ x^(-3/2:ℝ) := by
  exact rpow_le_rpow_of_exponent_le hx (by linarith : -1-p ≤ -3/2)

theorem wt_lip (hp : 2 ≤ p) (hq : 2 ≤ q) (hx : 1 ≤ x) :
    |Minor.wt p x-Minor.wt q x| ≤ |p-q| * x^(-3/2:ℝ) := by
  have hx' : 0 < x := by linarith
  unfold Minor.wt
  apply (pow_lip hx').trans
  rw [show -1-p-(-1-q)=-(p-q) by ring,abs_neg,abs_of_nonneg (log_nonneg hx)]
  have h1 := max_le (wt_le (show (3:ℝ) ≤ p+1 by linarith) hx)
    (wt_le (show (3:ℝ) ≤ q+1 by linarith) hx)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (mul_le_mul (show log x ≤ x by linarith [log_le_sub_one_of_pos hx']) h1
    (le_max_of_le_left (rpow_pos_of_pos hx' _).le) hx'.le).trans ?_
  rw [mul_comm,← rpow_add_one hx'.ne']
  exact rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem Packed.outer_le (hg : Packed m g) (j : ℕ) (hp : 2 ≤ p) :
    |outer m j p g| ≤ budget := by
  rw [← one_mul budget]
  refine hg.ray_le (weigh_int j (by linarith) hg.cont.measurable hg.bound) zero_le_one ?_
  intro x hx
  have hh := (edge_one _).trans hx.le
  rw [weigh,abs_mul,abs_of_pos (show 0 < Minor.wt p x from rpow_pos_of_pos (by linarith) _),one_mul]
  exact mul_le_mul_of_nonneg_right (wt_dom hp hh) (abs_nonneg _)

theorem Packed.outer_lip (hg : Packed m g) (j : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    |outer m j p g - outer m j q g| ≤ |p-q| * budget := by
  have hi (r : ℝ) (hr : 2 ≤ r) := weigh_int (p:=r) j (by linarith) hg.cont.measurable hg.bound
  unfold outer ray
  rw [← mul_sub,← integral_sub (hi p hp) (hi q hq)]
  apply hg.ray_le ((hi p hp).integrable.sub (hi q hq).integrable) (abs_nonneg _)
  intro x hx
  simp only [Pi.sub_apply,weigh,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (wt_lip hp hq ((edge_one _).trans hx.le)) (abs_nonneg _)
end EK.Transition
