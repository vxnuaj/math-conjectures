import EvenKhintchine.SlicePowers

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def core0 (N : ℝ) (u : ℕ → ℝ) :=
  -N^2*u 4 + N^2 + 4*N*u 3 + 3*N*u 4 - 7*N - 16*u 3 + 4*u 4 + 12

theorem core0_law (hn : 6 ≤ n) (hw : Normal w) :
    ((n:ℝ)-4)*weighted w 1 0 =
      2*intensity n 1*core0 (n:ℝ) (sums w) := by
  rw [weighted,show 0+4=4 by rfl,show 0+2=2 by rfl,
    mixed4 _ (spectrum n 1),mixed2 _ (spectrum n 1),mixed0 _ (spectrum n 1)]
  simp only [power4,power2,power0,hw.1,hw.2,core0]
  have h2 := singleCoeff2 hn
  have h4 := singleCoeff4 hn
  linear_combination
    (-(-8*sums w 3 + 8*sums w 4))*((n:ℝ)-4)*h2 +
    (-(8*sums w 3 - 6*sums w 4 - 2))*((n:ℝ)-4)*h4

def core1 (N : ℝ) (u : ℕ → ℝ) :=
  -8*N*u 3 - 5*N*u 4 + 8*N*u 5 + 5*N + 32*u 3 - 25*u 4 + 4*u 5 - 11

theorem core1_law (hn : 6 ≤ n) (hw : Normal w) :
    ((n:ℝ)-4)*weighted w 1 1 =
      2*intensity n 1*core1 (n:ℝ) (sums w) := by
  rw [weighted,show 1+4=5 by rfl,show 1+2=3 by rfl,
    mixed5 _ (spectrum n 1),mixed3 _ (spectrum n 1),mixed1 _ (spectrum n 1)]
  simp only [power5,power3,power1,hw.1,hw.2,core1]
  have h3 := singleCoeff3 hn
  have h5 := singleCoeff5 hn
  linear_combination
    (-(16*sums w 3 + 40*sums w 4 - 40*sums w 5 - 16))*((n:ℝ)-4)*h3 +
    (-(-30*sums w 4 + 24*sums w 5 + 6))*1*h5

def core2 (N : ℝ) (u : ℕ → ℝ) :=
  -13*N^2*u 4 + 8*N^2*u 6 + 5*N^2 - 20*N*u 3^2 + 52*N*u 3 + 39*N*u 4 - 48*N*u 5 + 12*N*u 6 - 35*N +
    20*u 3^2 - 88*u 3 + 52*u 4 - 24*u 5 + 4*u 6 + 36

theorem core2_law (hn : 6 ≤ n) (hw : Normal w) :
    ((n:ℝ)-4)*weighted w 1 2 =
      2*intensity n 1*core2 (n:ℝ) (sums w) := by
  rw [weighted,show 2+4=6 by rfl,show 2+2=4 by rfl,
    mixed6 _ (spectrum n 1),mixed4 _ (spectrum n 1),mixed2 _ (spectrum n 1)]
  simp only [power6,power4,power2,hw.1,hw.2,core2]
  have h2 := singleCoeff2 hn
  have h4 := singleCoeff4 hn
  have h6 := singleCoeff6 hn
  linear_combination
    (-(40*sums w 3^2 - 104*sums w 3 + 104*sums w 4 + 96*sums w 5 - 136*sums w 6))*((n:ℝ)-4)*h2 +
    (-(-80*sums w 3^2 + 184*sums w 3 - 78*sums w 4 - 240*sums w 5 + 240*sums w 6 - 26))*((n:ℝ)-4)*h4 +
    (-(40*sums w 3^2 - 80*sums w 3 + 144*sums w 5 - 120*sums w 6 + 16))*1*h6


end EK.Slice
