import Mathlib.Analysis.Complex.ExponentialBounds
import Covering.CapThreshold
import Covering.RowAveraging

/-! For small relative demands that exceed the pair cap, compress a
smaller row where the integer target lies just below the cap. -/
open Real
noncomputable section
namespace Cube.Compress
variable {n q d l r k t : ℕ} {p : ℝ}

lemma unit_loss (hq : 2 ≤ q) (hl : 2 ≤ l) (hk : 0 < k) :
    1 ≤ loss q (l+k) k := by
  have h : (2:ℝ) ≤ ↑(l+k:ℕ)*q := by
    exact_mod_cast hq.trans (Nat.le_mul_of_pos_left q (by omega))
  have h' := log_le_log (by norm_num : (0:ℝ) < 2) h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold loss
  nlinarith [log_two_gt_d9]

lemma slice_bounds (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hk : r^2 ≤ k)
    (hp : 0 ≤ p) (hu : p*((k:ℝ)+1)^2 ≤ 1) (hv : 1 < p*((k:ℝ)+2)^2) :
    let N := (number q (l+k) l:ℝ)
    ⌈p*N⌉₊ ≤ number q (l+k-2) (l-2) ∧
    (r:ℝ) ≤ p*N ∧ (r:ℝ)^2 * loss q (l+k) k ≤ p*N := by
  intro N
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have h : (r:ℝ)^2*loss q (l+k) k ≤ p*N := by
    apply le_of_mul_le_mul_right _ (show 0 < (k+2:ℝ)^2 by positivity)
    apply (threshold_size hr hk hq l).trans
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hn hv.le
  refine ⟨?_,?_,h⟩
  · have hc : N ≤ ((k:ℝ)+1)^2*number q (l+k-2) (l-2) := by
      have e := cap_lower q hl (Nat.le_add_right l k)
      rw [Nat.add_sub_cancel_left] at e
      unfold N
      exact_mod_cast e
    rw [Nat.ceil_le]
    apply (mul_le_mul_of_nonneg_left hc hp).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hu
  apply le_trans _ h
  have rr : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hx := unit_loss hq hl (show 0 < k by nlinarith)
  exact (show (r:ℝ) ≤ (r:ℝ)^2 by nlinarith).trans
    (le_mul_of_one_le_right (sq_nonneg _) hx)

variable [NeZero q]

lemma slice_target (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hk : r^2 ≤ k)
    (hn : l+k ≤ n) (hp : 0 ≤ p) (hu : p*((k:ℝ)+1)^2 ≤ 1) (hv : 1 < p*((k:ℝ)+2)^2) :
    affordable (Fin n) q (l+k) l ⌈p*number q (l+k) l⌉₊ ((1+6*err r)*p) := by
  let N := (number q (l+k) l:ℝ)
  let s := ⌈p*N⌉₊
  have kp : 0 < k := by nlinarith
  have np : 0 < N := Nat.cast_pos.mpr (number_pos (by omega))
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  obtain ⟨ht,hrp,hp'⟩ := slice_bounds hr hq hl hk hp hu hv
  have he : p*N ≤ (s:ℝ) := Nat.le_ceil _
  have sp : 0 < s := Nat.cast_pos.mp ((rp.trans_le hrp).trans_le he)
  have h := below_cap hr hq hl (by omega : l < l+k) hn
    (by nlinarith) sp ht (by rw [Nat.add_sub_cancel_left]; exact hp'.trans he)
  have es := err_low hr
  have ep := err_pos hr
  apply ((density_bound hn (by omega) (ht.trans (pair_le q hl (by omega)))).mp h).mono le_rfl
  have sf : frac q (l+k) l s ≤ (1+err r)*p := by
    change (s:ℝ)/N ≤ _
    rw [div_le_iff₀ np]
    apply (Nat.ceil_lt_add_one (mul_nonneg hp np.le)).le.trans
    have e : 1 ≤ err r*(p*N) := by
      rw [err,one_div,inv_mul_eq_div,one_le_div rp]
      exact hrp
    linarith
  apply (mul_le_mul_of_nonneg_left sf (by positivity : 0 ≤ 1+4*err r)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right es ep.le]) hp

theorem small_cap (hr : 64 ≤ r) (hq : 2 ≤ q) (hl : 2 ≤ l) (hd : l ≤ d)
    (hn : d ≤ n) (hu : number q (d-2) (l-2) < t)
    (hp : frac q d l t*((r:ℝ)^2+1)^2 ≤ 1) :
    affordable (Fin n) q d l t ((1+6*err r)*frac q d l t) := by
  let p := frac q d l t
  have pn : 0 ≤ p := frac_nn
  have h : 1 < p*(↑(d-l:ℕ)+1)^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) (number q (d-2) (l-2)))
    rw [one_mul,mul_assoc]
    apply lt_of_lt_of_le (show (number q (d-2) (l-2):ℝ) < t by exact_mod_cast hu)
    rw [← show p*number q d l = (t:ℝ) from frac_mul hd]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap_lower q hl hd) pn
  obtain ⟨k,hk,hm,h1,h2⟩ := first_cap h pn hp
  have a := slice_target hr hq hl hk (by omega : l+k ≤ n) pn h1 h2
  apply a.larger (by omega) (by omega)
  have he := mul_le_mul_of_nonneg_right (Nat.le_ceil (p*number q (l+k) l))
    (Nat.cast_nonneg (number q d l))
  rw [mul_right_comm,show p*number q d l = (t:ℝ) from frac_mul hd] at he
  exact_mod_cast he

end Cube.Compress
