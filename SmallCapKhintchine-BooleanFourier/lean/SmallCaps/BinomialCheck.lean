import SmallCaps.BinomialCount

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

def test (p q a m : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (count p q (k+1) * 2^m ≤ a * 2^(k+1)) && test p q a m k

theorem test_sound {p q a r : ℕ} (hc : test p q a m r = true)
    (hn : 0 < n) (hb : n ≤ r) : count p q n * 2^m ≤ a * 2^n := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hb.eq_or_lt with h|h
    · exact h ▸ hc.1
    exact ih hc.2 (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem test12 : test 73985 7936 217275915024 47 255 = true := by decide +kernel


theorem at8 : count 44 8 6 = 1 := by decide +kernel
theorem test8 : test 12545 2304 1 6 255 = true := by decide +kernel

theorem at9 : count 58 9 22 = 35443 := by decide +kernel
theorem test9 : test 8193 1280 35443 22 255 = true := by decide +kernel

theorem at10 : count 74 10 39 = 2604551808 := by decide +kernel
theorem test10 : test 20737 2816 2604551808 39 255 = true := by decide +kernel

theorem at11 : count 92 11 43 = 23756367768 := by decide +kernel
theorem test11 : test 6401 768 23756367768 43 255 = true := by decide +kernel

theorem at12 : count 112 12 47 = 217275915024 := by decide +kernel

end SmallCaps.Binomial

