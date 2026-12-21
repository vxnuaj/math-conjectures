import EvenKhintchine.LatticeRate

/-! An increasing normalization of the gap between the two flat profiles. -/
noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {m : ℕ} {a k q u v : ℝ}

def mainTerm (a q k : ℝ) := rate a q * cellMass q k - 1/(12*(a+1))*ends q k

def score (m : ℕ) (q : ℝ) :=
  2*atZero m*((m:ℝ)/(12*(m+1))-Z m q) + off m (mainTerm m q) + off m (R q)

theorem mainTerm_diff (ha : 2 ≤ a) (hk : 2 ≤ k) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    (-(v-u)/(8*a^2))*cellMass u k ≤ mainTerm a v k - mainTerm a u k := by
  have h1 : cellMass u k ≤ cellMass v k := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num))
      (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num))
    intro t ht
    exact rpow_le_rpow_of_exponent_le (by linarith [ht.1]) huv.le
  have h2 := mul_le_mul_of_nonneg_right (rate_diff ha hu huv)
    (cellMass_bounds (huv.le.trans hv) hk).1
  have h3 := mul_le_mul_of_nonneg_right (rate_bounds ha (hu.trans huv) hv).1 (sub_nonneg.mpr h1)
  have h4 := mul_le_mul_of_nonneg_left (inc_integral hu.le huv hv hk)
    (show 0 ≤ 1/(12*(a+1)) by positivity)
  rw [show 1/(4*(a+1)) = 3*(1/(12*(a+1))) by field_simp;norm_num] at h3
  unfold mainTerm
  linarith only [h2,h3,h4]

theorem mainTerm_total (he : Even m) (hm : 2 ≤ m) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    -(2*atZero m)*((v-u)/16) ≤ off m (mainTerm m v)-off m (mainTerm m u) := by
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_pos hm he
  have hh := off_mono he (fun _ hk => mainTerm_diff hr hk hu huv hv)
  rw [off_mul,off_sub m (mainTerm m v) (mainTerm m u)] at hh
  have h0 : -(v-u)/(8*(m:ℝ)^2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonpos_left (cellMass_total he (huv.le.trans hv)) h0).trans hh)
  field_simp
  nlinarith

theorem score_diff (he : Even m) (hm : 2 ≤ m) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    2*atZero m*((v-u)/108) ≤ score m v-score m u := by
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_left (Z_diff hr hu huv hv) (zero_pos hm he).le
  unfold score
  linarith only [hh,mainTerm_total he hm hu huv hv,R_total he hm hu.le huv hv]

theorem score_lt (he : Even m) (hm : 2 ≤ m) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    score m u < score m v := by
  have hp := zero_pos hm he
  have hd := sub_pos.mpr huv
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (score_diff he hm hu huv hv))

theorem score_small (he : Even m) (hm : 2 ≤ m) (hq : 0 < q) (hu : q ≤ 1/64) :
    score m q ≤ -(2*atZero m)/100 := by
  have hr : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_pos hm he
  have hq1 : q ≤ 1 := by linarith
  have hz := mul_le_mul_of_nonneg_left (Z_small hr hq hu) hp.le
  have hi : off m (R q) ≤ 0 := by
    have h := off_mono he (g:=fun _ => 0) (fun _ hk => R_nonpos hk hq1)
    simpa [off,Cube.avg] using h
  have hj : off m (mainTerm m q) ≤ atZero m/2 := by
    have hh := off_mono he (f:=mainTerm m q) (g:=fun k => 1/(4*(m:ℝ))*cellMass q k) (by
      intro k hk
      apply le_trans (sub_le_self _ _)
      · exact mul_le_mul_of_nonneg_right (rate_bounds hr hq hq1).2 (cellMass_bounds hq1 hk).1
      · unfold ends
        have : 0 < k-1 := by linarith
        positivity)
    rw [off_mul] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left (cellMass_total he hq1) (by positivity)).trans_eq ?_)
    field_simp;norm_num
  unfold score
  linarith only [hz,hi,hj]

end EK.Lattice
