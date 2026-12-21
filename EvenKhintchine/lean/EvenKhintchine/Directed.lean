import EvenKhintchine.Grid
import EvenKhintchine.Taylor

noncomputable section
namespace EK.Cert
open Real Finset
def sc (x : ℕ) := (x:ℝ)/W

theorem sc_nn (x : ℕ) : 0 ≤ sc x := by unfold sc W; positivity
theorem sc_pos {x : ℕ} (h : 0 < x) : 0 < sc x := by unfold sc W; positivity
theorem sc_add (x y : ℕ) : sc (x+y) = sc x + sc y := by simp [sc,add_div]
theorem sc_sub {x y : ℕ} (h : y ≤ x) : sc (x-y) = sc x - sc y := by
  simp [sc,Nat.cast_sub h,sub_div]

theorem down (a b : ℕ) (hb : 0 < b) : sc (a/b) ≤ (a:ℝ)/b/W := by
  unfold sc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b/W ≤ sc (a/b+1) := by
  unfold sc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_div_mul_add (a:=a) hb).le.trans (by rw [add_mul,one_mul])

theorem logN_bound (z n : ℕ) : sc (logN z n) ≤ logs (sc z) n := by
  induction n with
  | zero => simp [logs,sc,logN]
  | succ n ih =>
    rw [logN,sc_add,logs,sum_range_succ]
    refine add_le_add ih ((down _ _ (by unfold W; positivity)).trans (le_of_eq ?_))
    unfold sc W
    push_cast
    rw [div_pow]
    field_simp

theorem rad_bound (x y : ℕ) :
    1/24 - sc x^2/720 + sc y^4/40320 ≤ sc (rad x y) := by
  have h1 : 1/24 ≤ sc (W/24+1) := by norm_num [W,sc]
  have h2 : sc y^4/40320 ≤ sc (y^4/(40320*W^3)+1) := by
    apply le_trans _ (up _ _ (by unfold W; norm_num))
    unfold sc W; push_cast; exact le_of_eq (by ring)
  have h3 : sc (x^2/(720*W)) ≤ sc x^2/720 := by
    apply le_trans (down _ _ (by unfold W; norm_num)) _
    unfold sc W; push_cast; exact le_of_eq (by ring)
  have h4 (a b : ℕ) : sc a - sc b ≤ sc (a-b) := by
    rcases le_total b a with h|h
    · exact (sc_sub h).symm.le
    · exact le_trans (sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
        (Nat.cast_nonneg _))) (sc_nn _)
  unfold rad
  apply le_trans _ (h4 _ _)
  rw [sc_add]; linarith

theorem low_bound (y r : ℕ) (h : 0 < low y r) : sc (low y r) ≤ 1/2-sc y^2*sc r := by
  unfold low at *
  rw [sc_sub (by omega)]
  have h1 : sc (W/2) = 1/2 := by norm_num [sc,W]
  rw [h1]
  apply sub_le_sub_left
  apply le_trans _ (up _ _ (by unfold W; norm_num))
  unfold sc W; push_cast; exact le_of_eq (by ring)

theorem zed_bound (x p : ℕ) : sc (zed x p) ≤ sc x^2*sc p := by
  unfold zed
  apply le_trans (down _ _ (by unfold W; norm_num)) _
  unfold sc W; push_cast; exact le_of_eq (by ring)

theorem curv_bound (p z r : ℕ) (h : 0 < curv p z r) :
    sc (curv p z r) ≤ sc p^2*logs (sc z) 34 - sc r := by
  unfold curv at *
  rw [sc_sub (by omega)]
  exact sub_le_sub_right (le_trans (zed_bound p (logN z 34))
    (mul_le_mul_of_nonneg_left (logN_bound _ _) (sq_nonneg _))) _

theorem central_bound (y u : ℕ) :
    sc (central y u) ≤ sc u/(1+2*sc y^2*sc u) := by
  unfold central
  apply le_trans (down _ _ (by unfold W; positivity)) _
  unfold sc W; push_cast; apply le_of_eq
  field_simp
  ring

theorem pow15_bound (c : ℕ) : sc c^15 ≤ sc (c^15/W^14+1) := by
  apply le_trans _ (up _ _ (by unfold W; positivity))
  unfold sc W; push_cast; exact le_of_eq (by ring)

end EK.Cert
