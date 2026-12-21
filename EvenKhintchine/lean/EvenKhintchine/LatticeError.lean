import EvenKhintchine.LatticeKernel

noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {k q u v t : ℝ} {m : ℕ}

def tail (q x : ℝ) := x^(q-2)/(2-q)
def tailDiff (u v x : ℝ) := tail v x - tail u x

theorem tail_int (hk : 2 ≤ k) (hq : q ≤ 1) :
    (∫ t in (-1:ℝ)..1, (k+t)^(q-3)) = tail q (k-1)-tail q (k+1) := by
  have h (x : ℝ) (hx : x ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun t => -tail q (k+t)) ((k+x)^(q-3)) x := by
    rw [uIcc_of_le (by norm_num)] at hx
    have hd := ((hasDerivAt_id' x).const_add k).rpow_const (p:=q-2)
      (.inl (cell_pos hk hx).ne')
    convert! (hd.div_const (2-q)).neg using 1
    rw [show q-2-1=q-3 by ring]
    have : 0 < 2-q := by linarith
    field_simp;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num)),← sub_eq_add_neg]
  ring

theorem tailDiff_nn (huv : u < v) (hv : v ≤ 1) (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ tailDiff u v x := by
  rw [tailDiff,sub_nonneg,tail,tail]
  exact div_le_div₀ (by positivity) (rpow_le_rpow_of_exponent_le hx (by linarith))
    (by linarith) (by linarith)

theorem remainder_diff (hk : 2 ≤ k) (huv : u < v) (hv : v ≤ 1) :
    -(1/24)*(tailDiff u v (k-1)-tailDiff u v (k+1)) ≤ remainder v k - remainder u k := by
  have hi (q : ℝ) := cell_int (rem_cont hk q) le_rfl le_rfl (by norm_num)
  have hj (q : ℝ) := cell_int (cell_pow_cont hk (q-3)) le_rfl le_rfl (by norm_num)
  rw [tailDiff,tailDiff,sub_sub_sub_comm,← tail_int hk hv,← tail_int hk (huv.le.trans hv),
    ← intervalIntegral.integral_sub (hj v) (hj u),← intervalIntegral.integral_const_mul,
    remainder,remainder,← intervalIntegral.integral_sub (hi v) (hi u)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((hj v).sub (hj u)).const_mul _) ((hi v).sub (hi u))
  intro t ht
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_right (V_bound ht)
    (sub_nonneg.mpr (rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith)))

theorem R_diff (hk : 2 ≤ k) (huv : u < v) (hv : v ≤ 1) :
    -((1-v)*(2-v)/24)*(tailDiff u v (k-1)-tailDiff u v (k+1)) ≤ R v k-R u k := by
  have h0 : 0 ≤ (1-v)*(2-v) := mul_nonneg (by linarith) (by linarith)
  have hh : (1-v)*(2-v) ≤ (1-u)*(2-u) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have ht := mul_le_mul_of_nonneg_left (remainder_diff hk huv hv) h0
  unfold R
  linarith only [ht,mul_le_mul_of_nonpos_right hh (remainder_nonpos hk (huv.le.trans hv))]

theorem R_total (he : Even m) (hm : 2 ≤ m) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    -(2*atZero m)*((v-u)/48) ≤ off m (R v)-off m (R u) := by
  have hp := zero_pos hm he
  have h0 : 0 ≤ (1-v)*(2-v)/24 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hh := off_bound he (tailDiff_nn huv hv)
  have ht := off_mono he (fun _ hk => R_diff hk huv hv)
  rw [off_mul,off_sub m (R v) (R u)] at ht
  refine le_trans ?_ ((mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr h0)).trans ht)
  rw [tailDiff,tail,tail,one_rpow,one_rpow]
  have h1 : 0 < 2-u := by linarith
  have h2 : 0 < 2-v := by linarith
  have h3 : (1-v)/(2-u) ≤ 1/2 := by rw [div_le_div_iff₀ h1 (by norm_num)];linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (v-u)*atZero m by
    exact mul_nonneg (sub_nonneg.mpr huv.le) hp.le)
  field_simp at h4 ⊢
  linarith only [h4]
end EK.Lattice
