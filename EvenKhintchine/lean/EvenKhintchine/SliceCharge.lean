import EvenKhintchine.SliceObserve
import EvenKhintchine.SliceBlocks0
import EvenKhintchine.SliceBlocks1
import EvenKhintchine.SliceShort0
import EvenKhintchine.SliceShort1

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Cube Lattice Real
variable {n : ℕ} {w : Fin n → ℝ} {q : ℝ}

theorem shortA_mark (hn : 6 ≤ n) (hw : Normal w) :
    ((n:ℝ)-4)*mark w 1 shortA = 2*intensity n 1*short0 n (sums w) := by
  have he : 10000*mark w 1 shortA =
      (-3070)*weighted w 1 0 +
      4683*weighted w 1 1 +
      1208*weighted w 1 2 := by
    simp only [mark,observe,weighted_eq,← avg_mul,← avg_add]
    apply avg_congr
    intro z
    unfold shortA
    ring
  unfold short0
  linear_combination ((n:ℝ)-4)/10000*he +
    ((-3070)/10000)*core0_law hn hw +
    (4683/10000)*core1_law hn hw +
    (1208/10000)*core2_law hn hw

theorem shortB_mark (hn : 6 ≤ n) (hw : Normal w) :
    ((n:ℝ)-4)*mark w 1 shortB = 2*intensity n 1*short1 n (sums w) := by
  have he : 10000*mark w 1 shortB =
      3010*weighted w 1 0 +
      2192*weighted w 1 1 +
      414*weighted w 1 2 := by
    simp only [mark,observe,weighted_eq,← avg_mul,← avg_add]
    apply avg_congr
    intro z
    unfold shortB
    ring
  unfold short1
  linear_combination ((n:ℝ)-4)/10000*he +
    (3010/10000)*core0_law hn hw +
    (2192/10000)*core1_law hn hw +
    (414/10000)*core2_law hn hw

theorem longA_mark (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*mark w 1 longA = 2*intensity n 1*tall0 n (sums w) := by
  have he : 10000000*mark w 1 longA =
      (-8790000)*weighted w 1 0 +
      3775400*weighted w 1 1 +
      4548000*weighted w 1 2 +
      258330*weighted w 1 3 +
      (-518270)*weighted w 1 4 +
      (-28360)*weighted w 1 5 +
      19805*weighted w 1 6 := by
    simp only [mark,observe,weighted_eq,← avg_mul,← avg_add]
    apply avg_congr
    intro z
    unfold longA
    ring
  unfold tall0
  linear_combination ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)/10000000*he +
    ((-8790000)/10000000)*major0_law hn hw +
    (3775400/10000000)*major1_law hn hw +
    (4548000/10000000)*major2_law hn hw +
    (258330/10000000)*major3_law hn hw +
    ((-518270)/10000000)*major4_law hn hw +
    ((-28360)/10000000)*major5_law hn hw +
    (19805/10000000)*major6_law hn hw

theorem longB_mark (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*mark w 1 longB = 2*intensity n 1*tall1 n (sums w) := by
  have he : 10000000*mark w 1 longB =
      1458000*weighted w 1 0 +
      2540400*weighted w 1 1 +
      1290700*weighted w 1 2 +
      (-87270)*weighted w 1 3 +
      (-142240)*weighted w 1 4 +
      (-690)*weighted w 1 5 +
      5064*weighted w 1 6 := by
    simp only [mark,observe,weighted_eq,← avg_mul,← avg_add]
    apply avg_congr
    intro z
    unfold longB
    ring
  unfold tall1
  linear_combination ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)/10000000*he +
    (1458000/10000000)*major0_law hn hw +
    (2540400/10000000)*major1_law hn hw +
    (1290700/10000000)*major2_law hn hw +
    ((-87270)/10000000)*major3_law hn hw +
    ((-142240)/10000000)*major4_law hn hw +
    ((-690)/10000000)*major5_law hn hw +
    (5064/10000000)*major6_law hn hw


theorem long_charge (hn : 39 ≤ n) (hw : Normal w) (hq : 0 ≤ q) (hu : q ≤ 1) :
    mark w 1 (poly true q) ≤ 2*intensity n 1*largeBudget q (1-sums w 3) (1-sums w 4)
      (initial n (1-sums w 3) (1-sums w 4)) := by
  have ht : 10 ≤ n := by omega
  have hN : (39:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hi := intensity_nn (by omega : 3 ≤ n) 1
  have hh := mix_mono hq hu (tall0_le hw hN) (tall1_le hw hN)
  rw [mark_mix]
  change mix q (mark w 1 longA) (mark w 1 longB) ≤ _
  apply le_of_mul_le_mul_left _ hz
  unfold largeBudget rate initialFee initial mix
  unfold mix at hh
  linear_combination (1-q)*longA_mark ht hw + q*longB_mark ht hw + (2*intensity n 1)*hh

theorem short_charge (hn : 7 ≤ n) (ho : Odd n) (ht : n < 39) (hw : Normal w)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    mark w 1 (poly false q) ≤ 2*intensity n 1*smallBudget n q (1-sums w 3)
      (initial n (1-sums w 3) (1-sums w 4)) := by
  have h6 : 6 ≤ n := by omega
  have hN : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ 38 := by exact_mod_cast (show n ≤ 38 by omega)
  have hz : 0 < (n:ℝ)-4 := by linarith
  have hi := intensity_nn (by omega : 3 ≤ n) 1
  have hh : mix q (short0 n (sums w)) (short1 n (sums w)) ≤
      mix q (((n:ℝ)-4)*smallBudget n 0 (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4)))
        (((n:ℝ)-4)*smallBudget n 1 (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4))) := by
    by_cases h : n=7
    · have e : (n:ℝ)=7 := by exact_mod_cast h
      rw [e]
      exact mix_mono hq hu (short0_seven hw e) (short1_seven hw e)
    have hh : (9:ℝ) ≤ n := by
      obtain ⟨j,hj⟩ := ho
      exact_mod_cast (show 9 ≤ n by omega)
    exact mix_mono hq hu (short0_between hw hh hN') (short1_between hw hh hN')
  rw [mark_mix,small_mix]
  change mix q (mark w 1 shortA) (mark w 1 shortB) ≤ _
  apply le_of_mul_le_mul_left _ hz
  unfold mix at hh ⊢
  linear_combination (1-q)*shortA_mark h6 hw + q*shortB_mark h6 hw + (2*intensity n 1)*hh

end EK.Slice
