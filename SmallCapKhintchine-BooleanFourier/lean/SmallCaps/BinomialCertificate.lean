import SmallCaps.BinomialCheck
import SmallCaps.BinomialBump

noncomputable section
namespace SmallCaps.Binomial
open Real Finset SmallCaps.Tilt SmallCaps.GV
variable {n m i j k : ℕ} {x y t : ℝ}

def Best (p q a m : ℕ) : Prop :=
  upperTail (equalRow m) (threshold p q) = (a:ℝ)/2^m ∧
  ∀ n : ℕ, 0 < n → upperTail (equalRow n) (threshold p q) ≤ (a:ℝ)/2^m


structure Plateau (p q s b a m : ℕ) : Prop where
  width : 0 < m
  sep : threshold p q < threshold s b
  last : upperTail (equalRow m) (threshold s b) = (a:ℝ)/2^m
  all : ∀ t, threshold p q < t → ∀ n : ℕ, 0 < n → upperTail (equalRow n) t ≤ (a:ℝ)/2^m

theorem Plateau.best {p q s b a : ℕ} (H : Plateau p q s b a m) :
    Best s b a m := ⟨H.last,H.all _ H.sep⟩

theorem certified {p q s b a : ℕ} {r z e : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hs : 0 < s) (hb : 0 < b)
    (hh : (p:ℝ)/q < (s:ℝ)/b)
    (he : count s b m = a) (hc : test (256*p+1) (256*q) a m 255 = true)
    (hr : 0 < r) (hr' : r^2 ≤ (p:ℝ)/q)
    (hz : 2*z*(256+1) ≤ 256*((p:ℝ)/q)-1) (he' : e ≤ exp z)
    (ha : 81/200*(1/r+1/16) ≤ (a:ℝ)/2^m*e) :
    Plateau p q s b a m := by
  refine ⟨hm,?_,?_,?_⟩
  · rw [← sq_lt_sq₀ (threshold_pos hp hq).le (threshold_pos hs hb).le,threshold_sq,threshold_sq]
    exact hh
  · rw [row_count hs hb hm,he]
  intro t ht' n hn
  rcases le_or_gt n 255 with hi|hi
  · apply (bump_bound hp hq hn hi ht').trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast test_sound hc hn hi
  apply (monotone_level _ ht'.le).trans
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast (show 256 ≤ n by omega)
  have ht := threshold_pos hp hq
  have hr'' : r ≤ threshold p q := le_of_sq_le_sq (by rwa [threshold_sq]) ht.le
  have hh' : 2*z*((n:ℝ)+1) ≤ n*(threshold p q)^2-1 := by
    rw [threshold_sq]
    have hl : 2*z ≤ (p:ℝ)/q := by
      linarith only [hz,show 0 ≤ (p:ℝ)/q by positivity]
    linarith only [hz,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hn')]
  apply le_of_mul_le_mul_right _ (exp_pos z)
  apply (walk_bound ht (by omega) hh').trans
  apply le_trans _ (ha.trans (mul_le_mul_of_nonneg_left he' (by positivity)))
  linarith only [one_div_le_one_div_of_le hr hr'']

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem exp8 : (13:ℝ) ≤ exp 2.7 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.7) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem plateau8 : Plateau 49 9 44 8 1 6 := by
  apply certified (p := 49) (q := 9) (r := 2.33) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) at8 test8 (by norm_num) (by norm_num) (by norm_num) exp8
  norm_num

theorem best8 : Best 44 8 1 6 := plateau8.best

theorem exp9 : (23:ℝ) ≤ exp 3.18 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.18) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem plateau9 : Plateau 32 5 58 9 35443 22 := by
  apply certified (p := 32) (q := 5) (r := 2.52) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) at9 test9 (by norm_num) (by norm_num) (by norm_num) exp9
  norm_num

theorem best9 : Best 58 9 35443 22 := plateau9.best

theorem exp10 : (38:ℝ) ≤ exp 3.66 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.66) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem plateau10 : Plateau 81 11 74 10 2604551808 39 := by
  apply certified (p := 81) (q := 11) (r := 2.71) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) at10 test10 (by norm_num) (by norm_num) (by norm_num) exp10
  norm_num

theorem best10 : Best 74 10 2604551808 39 := plateau10.best

theorem exp11 : (62:ℝ) ≤ exp 4.14 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4.14) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem plateau11 : Plateau 25 3 92 11 23756367768 43 := by
  apply certified (p := 25) (q := 3) (r := 2.88) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) at11 test11 (by norm_num) (by norm_num) (by norm_num) exp11
  norm_num

theorem best11 : Best 92 11 23756367768 43 := plateau11.best

theorem exp12 : (103:ℝ) ≤ exp 4.64 := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4.64) 14)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem plateau12 : Plateau 289 31 112 12 217275915024 47 := by
  apply certified (p := 289) (q := 31) (r := 3.05) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) at12 test12 (by norm_num) (by norm_num) (by norm_num) exp12
  norm_num

theorem best12 : Best 112 12 217275915024 47 := plateau12.best

end SmallCaps.Binomial

