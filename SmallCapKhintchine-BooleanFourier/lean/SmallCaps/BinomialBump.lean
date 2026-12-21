import SmallCaps.BinomialCount

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

/-! For small widths the smallest positive difference between squared
walk levels and p/q is at least 1/(256q). -/

theorem bump_selected {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (hs : n ≤ 255)
    (h : threshold p q*√(n:ℝ) < level n i) :
    selected (256*p+1) (256*q) n i = true := by
  have hl := mul_pos (threshold_pos hp hq) (show 0 < √(n:ℝ) by positivity)
  have hi : n ≤ 2*i := by exact_mod_cast sub_nonneg.mp (hl.trans h).le
  have hh := (sq_lt_sq₀ hl.le (hl.trans h).le).mpr h
  rw [mul_pow,sq_sqrt (by positivity),threshold_sq,div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity),mul_comm _ (q:ℝ)] at hh
  rw [show level n i = ((2*i-n:ℕ):ℝ) by rw [Nat.cast_sub hi]; unfold level; push_cast; rfl] at hh
  have hm : p*n < q*(2*i-n)^2 := by exact_mod_cast hh
  rw [selected,decide_eq_true_eq,show (256*p+1)*n = 256*(p*n)+n by ring,mul_assoc]
  omega

theorem bump_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (hs : n ≤ 255)
    (ht : threshold p q < t) :
    upperTail (equalRow n) t ≤ (count (256*p+1) (256*q) n : ℝ)/2^n := by
  rw [row_law hn,count_eq,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · have hh := bump_selected hp hq hn hs
      ((mul_lt_mul_of_pos_right ht (show 0 < √(n:ℝ) by positivity)).trans_le hi)
    simp only [term,hh,if_true,mass,le_refl]
  positivity

theorem monotone_level (a : Vec n) (h : x ≤ y) : upperTail a y ≤ upperTail a x := by
  apply E_le
  intro z
  split_ifs <;> linarith

end SmallCaps.Binomial

