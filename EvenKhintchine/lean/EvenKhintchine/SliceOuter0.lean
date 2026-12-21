import EvenKhintchine.SlicePowers

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def outer0 (N k : ℝ) (u : ℕ → ℝ) :=
  -4*k^2*N^2*u 3 + 3*k^2*N^2*u 4 + k^2*N^2 + 36*k^2*N*u 3 - 27*k^2*N*u 4 - 9*k^2*N - 80*k^2*u 3 +
    60*k^2*u 4 + 20*k^2 - N^4*u 4 + N^4 + 4*N^3*u 3 + 11*N^3*u 4 - 15*N^3 - 44*N^2*u 3 - 38*N^2*u 4 +
    82*N^2 + 152*N*u 3 + 40*N*u 4 - 192*N - 160*u 3 + 160

theorem outer0_law (hn : 6 ≤ n) (hw : Normal w) (k : ℝ) :
    ((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*weighted w k 0 =
      2*intensity n k*outer0 (n:ℝ) k (sums w) := by
  rw [weighted,show 0+4=4 by rfl,show 0+2=2 by rfl,
    mixed4 _ (spectrum n k),mixed2 _ (spectrum n k),mixed0 _ (spectrum n k)]
  simp only [power4,power2,power0,hw.1,hw.2,outer0]
  have h2 := farCoeff2 hn k
  have h4 := farCoeff4 hn k
  linear_combination
    (-(-8*sums w 3 + 8*sums w 4))*((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*h2 +
    (-(8*sums w 3 - 6*sums w 4 - 2))*((n:ℝ)-4)*((n:ℝ)-5)*h4

def outer1 (N k : ℝ) (u : ℕ → ℝ) :=
  15*k^3*N*u 4 - 12*k^3*N*u 5 - 3*k^3*N - 75*k^3*u 4 + 60*k^3*u 5 + 15*k^3 - 8*k*N^3*u 3 - 5*k*N^3*u 4
    + 8*k*N^3*u 5 + 5*k*N^3 + 96*k*N^2*u 3 + 15*k*N^2*u 4 - 60*k*N^2*u 5 - 51*k*N^2 - 376*k*N*u 3 +
    110*k*N*u 4 + 100*k*N*u 5 + 166*k*N + 480*k*u 3 - 300*k*u 4 - 180*k

theorem outer1_law (hn : 6 ≤ n) (hw : Normal w) (k : ℝ) :
    ((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*weighted w k 1 =
      2*intensity n k*outer1 (n:ℝ) k (sums w) := by
  rw [weighted,show 1+4=5 by rfl,show 1+2=3 by rfl,
    mixed5 _ (spectrum n k),mixed3 _ (spectrum n k),mixed1 _ (spectrum n k)]
  simp only [power5,power3,power1,hw.1,hw.2,outer1]
  have h3 := farCoeff3 hn k
  have h5 := farCoeff5 hn k
  linear_combination
    (-(16*sums w 3 + 40*sums w 4 - 40*sums w 5 - 16))*((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*h3 +
    (-(-30*sums w 4 + 24*sums w 5 + 6))*((n:ℝ)-5)*h5

def outer2 (N k : ℝ) (u : ℕ → ℝ) :=
  -20*k^4*u 3^2 + 40*k^4*u 3 - 72*k^4*u 5 + 60*k^4*u 6 - 8*k^4 + 20*k^2*N^2*u 3^2 - 52*k^2*N^2*u 3 +
    39*k^2*N^2*u 4 + 48*k^2*N^2*u 5 - 60*k^2*N^2*u 6 + 5*k^2*N^2 - 60*k^2*N*u 3^2 + 228*k^2*N*u 3 -
    351*k^2*N*u 4 + 180*k^2*N*u 6 + 3*k^2*N - 240*k^2*u 3 + 780*k^2*u 4 - 480*k^2*u 5 - 60*k^2 -
    13*N^4*u 4 + 8*N^4*u 6 + 5*N^4 - 20*N^3*u 3^2 + 52*N^3*u 3 + 143*N^3*u 4 - 48*N^3*u 5 - 52*N^3*u 6 -
    75*N^3 + 160*N^2*u 3^2 - 452*N^2*u 3 - 494*N^2*u 4 + 312*N^2*u 5 + 88*N^2*u 6 + 386*N^2 - 400*N*u
    3^2 + 1256*N*u 3 + 520*N*u 4 - 528*N*u 5 - 32*N*u 6 - 816*N + 320*u 3^2 - 1120*u 3 + 192*u 5 + 608

theorem outer2_law (hn : 6 ≤ n) (hw : Normal w) (k : ℝ) :
    ((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*weighted w k 2 =
      2*intensity n k*outer2 (n:ℝ) k (sums w) := by
  rw [weighted,show 2+4=6 by rfl,show 2+2=4 by rfl,
    mixed6 _ (spectrum n k),mixed4 _ (spectrum n k),mixed2 _ (spectrum n k)]
  simp only [power6,power4,power2,hw.1,hw.2,outer2]
  have h2 := farCoeff2 hn k
  have h4 := farCoeff4 hn k
  have h6 := farCoeff6 hn k
  linear_combination
    (-(40*sums w 3^2 - 104*sums w 3 + 104*sums w 4 + 96*sums w 5 - 136*sums w 6))*((n:ℝ)-3)*((n:ℝ)-4)*((n:ℝ)-5)*h2 +
    (-(-80*sums w 3^2 + 184*sums w 3 - 78*sums w 4 - 240*sums w 5 + 240*sums w 6 - 26))*((n:ℝ)-4)*((n:ℝ)-5)*h4 +
    (-(40*sums w 3^2 - 80*sums w 3 + 144*sums w 5 - 120*sums w 6 + 16))*1*h6


end EK.Slice
