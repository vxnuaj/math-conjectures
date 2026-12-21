import EvenKhintchine.LatticePrimitive

noncomputable section
namespace EK.Lattice
open Real Set MeasureTheory
variable {k q u v x y : ℝ} {m : ℕ}

def cellMass (q k : ℝ) := ∫ t in (-1:ℝ)..1, (k+t)^q
def ends (q k : ℝ) := (k-1)^q+(k+1)^q
def inc (u v x : ℝ) := x^v-x^u

theorem cellMass_formula (hq : 0 ≤ q) (hk : 2 ≤ k) :
    cellMass q k = ((k+1)^(q+1)-(k-1)^(q+1))/(q+1) := by
  have hd (t : ℝ) (ht : t ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (fun s => (k+s)^(q+1)/(q+1)) ((k+t)^q) t := by
    rw [uIcc_of_le (by norm_num)] at ht
    have h := ((hasDerivAt_id' t).const_add k).rpow_const (p:=q+1)
      (.inl (cell_pos hk ht).ne')
    convert! h.div_const (q+1) using 1
    rw [add_sub_cancel_right];field_simp
  rw [cellMass,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num)),← sub_eq_add_neg,sub_div]

theorem cellMass_bounds (hq : q ≤ 1) (hk : 2 ≤ k) :
    0 ≤ cellMass q k ∧ cellMass q k ≤ 2*k := by
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) (fun _ ht =>
      rpow_nonneg (cell_pos hk ht).le _)
  have h1 : cellMass 1 k = 2*k := by
    rw [cellMass_formula (by norm_num) hk]
    norm_num [rpow_two];ring
  rw [← h1]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num))
    (cell_int (cell_pow_cont hk _) le_rfl le_rfl (by norm_num))
  intro t ht
  exact rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hq

theorem cellMass_total (he : Even m) (hq : q ≤ 1) :
    off m (cellMass q) ≤ 2*(m*atZero m) := by
  have hh := off_mono he (fun _ hk => (cellMass_bounds hq hk).2)
  rwa [off_mul,off_first he] at hh

theorem inc_nn (huv : u < v) (hx : 1 ≤ x) : 0 ≤ inc u v x :=
  sub_nonneg.mpr (rpow_le_rpow_of_exponent_le hx huv.le)

theorem inc_eq (u v : ℝ) (hx : 1 ≤ x) :
    inc u v x = x^u*(x^(v-u)-1) := by
  rw [inc,mul_sub,← rpow_add (by linarith : 0<x),add_sub_cancel,mul_one]

theorem inc_mono (hu : 0 ≤ u) (huv : u < v) (hx : 1 ≤ x) (h : x ≤ y) :
    inc u v x ≤ inc u v y := by
  rw [inc_eq _ _ hx,inc_eq _ _ (hx.trans h)]
  exact mul_le_mul (rpow_le_rpow (by linarith) h hu)
    (sub_le_sub_right (rpow_le_rpow (by linarith) h (sub_nonneg.mpr huv.le)) _)
    (sub_nonneg.mpr (one_le_rpow hx (sub_nonneg.mpr huv.le))) (rpow_nonneg (by linarith) _)

theorem inc_upper (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hk : 2 ≤ k) :
    inc u v (k+1) ≤ 3*inc u v k := by
  have h0 := sub_nonneg.mpr huv.le
  have hk' : 0 < k := by linarith
  have h1 : (k+1)^u ≤ (3/2)*k^u := by
    have h := rpow_le_rpow_of_exponent_le (show 1 ≤ (3:ℝ)/2 by norm_num)
      (show u ≤ 1 by linarith)
    rw [rpow_one] at h
    refine le_trans (rpow_le_rpow (by positivity) (by linarith : k+1 ≤ 3/2*k) hu) ?_
    rw [mul_rpow (by norm_num) hk'.le]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h2 : (k+1)^(v-u)-1 ≤ 2*(k^(v-u)-1) := by
    have hh := (concaveOn_rpow h0 (by linarith)).2
      (mem_Ici.mpr (by positivity : 0 ≤ k+1)) (mem_Ici.mpr zero_le_one)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,one_rpow] at hh
    have ht := hh.trans (rpow_le_rpow (by linarith) (by linarith : 1/2*(k+1)+1/2*1 ≤ k) h0)
    linarith
  rw [inc_eq _ _ (by linarith : 1 ≤ k+1),inc_eq _ _ (by linarith : 1 ≤ k)]
  exact (mul_le_mul h1 h2 (sub_nonneg.mpr (one_le_rpow (by linarith) h0))
    (by positivity)).trans_eq (by ring)

theorem inc_integral (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hk : 2 ≤ k) :
    ends v k - ends u k ≤ 3*(cellMass v k-cellMass u k) := by
  let f := fun t => inc u v (k+t)
  have hi {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    cell_int ((cell_pow_cont hk v).sub (cell_pow_cont hk u)) ha hb hab
  have h1 : inc u v (k-1) ≤ ∫ t in (-1:ℝ)..0, f t := by
    have hh := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 0)
      (intervalIntegrable_const (c:=inc u v (k-1))) (hi le_rfl (by norm_num) (by norm_num))
      (fun t ht => inc_mono hu huv (by linarith) (by linarith [ht.1] : k-1 ≤ k+t))
    simpa using hh
  have h2 : inc u v k ≤ ∫ t in (0:ℝ)..1, f t := by
    have hh := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (c:=inc u v k)) (hi (by norm_num) le_rfl zero_le_one)
      (fun t ht => inc_mono hu huv (by linarith) (by linarith [ht.1] : k ≤ k+t))
    simpa using hh
  have hh := add_le_add h1 h2
  rw [intervalIntegral.integral_add_adjacent_intervals (hi le_rfl (by norm_num) (by norm_num))
    (hi (by norm_num) le_rfl zero_le_one)] at hh
  unfold f inc at hh
  rw [intervalIntegral.integral_sub (cell_int (cell_pow_cont hk v) le_rfl le_rfl (by norm_num))
    (cell_int (cell_pow_cont hk u) le_rfl le_rfl (by norm_num))] at hh
  have h3 := inc_nn huv (by linarith : 1 ≤ k-1)
  have h4 := inc_upper hu huv hv hk
  unfold inc at h3 h4
  unfold ends cellMass
  linarith only [hh,h3,h4]
end EK.Lattice
