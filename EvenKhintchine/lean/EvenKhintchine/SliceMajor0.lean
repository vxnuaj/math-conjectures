import EvenKhintchine.SlicePowers

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def major0 (N : ℝ) (u : ℕ → ℝ) :=
  -N^5*u 4 + N^5 + 4*N^4*u 3 + 19*N^4*u 4 - 23*N^4 - 80*N^3*u 3 - 120*N^3*u 4 + 200*N^3 + 560*N^2*u 3
    + 260*N^2*u 4 - 820*N^2 - 1600*N*u 3 + 16*N*u 4 + 1584*N + 1536*u 3 - 384*u 4 - 1152

theorem major0_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 0 =
      2*intensity n 1*major0 (n:ℝ) (sums w) := by
  rw [weighted,show 0+4=4 by rfl,show 0+2=2 by rfl,
    mixed4 _ (spectrum n 1),mixed2 _ (spectrum n 1),mixed0 _ (spectrum n 1)]
  simp only [power4,power2,power0,hw.1,hw.2,major0]
  have h2 := centerCoeff2 hn
  have h4 := centerCoeff4 hn
  linear_combination
    (-(-8*sums w 3 + 8*sums w 4))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h2 +
    (-(8*sums w 3 - 6*sums w 4 - 2))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h4

def major1 (N : ℝ) (u : ℕ → ℝ) :=
  -8*N^4*u 3 - 5*N^4*u 4 + 8*N^4*u 5 + 5*N^4 + 160*N^3*u 3 + 55*N^3*u 4 - 124*N^3*u 5 - 91*N^3 -
    1120*N^2*u 3 + 20*N^2*u 4 + 544*N^2*u 5 + 556*N^2 + 3200*N*u 3 - 1420*N*u 4 - 464*N*u 5 - 1316*N -
    3072*u 3 + 2400*u 4 - 384*u 5 + 1056

theorem major1_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 1 =
      2*intensity n 1*major1 (n:ℝ) (sums w) := by
  rw [weighted,show 1+4=5 by rfl,show 1+2=3 by rfl,
    mixed5 _ (spectrum n 1),mixed3 _ (spectrum n 1),mixed1 _ (spectrum n 1)]
  simp only [power5,power3,power1,hw.1,hw.2,major1]
  have h3 := centerCoeff3 hn
  have h5 := centerCoeff5 hn
  linear_combination
    (-(16*sums w 3 + 40*sums w 4 - 40*sums w 5 - 16))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h3 +
    (-(-30*sums w 4 + 24*sums w 5 + 6))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h5

def major2 (N : ℝ) (u : ℕ → ℝ) :=
  -13*N^5*u 4 + 8*N^5*u 6 + 5*N^5 - 20*N^4*u 3^2 + 52*N^4*u 3 + 247*N^4*u 4 - 48*N^4*u 5 - 116*N^4*u 6
    - 115*N^4 + 340*N^3*u 3^2 - 920*N^3*u 3 - 1560*N^3*u 4 + 744*N^3*u 5 + 420*N^3*u 6 + 976*N^3 -
    1840*N^2*u 3^2 + 5360*N^2*u 3 + 3380*N^2*u 4 - 3264*N^2*u 5 + 80*N^2*u 6 - 3716*N^2 + 3440*N*u 3^2 -
    11680*N*u 3 + 208*N*u 4 + 2784*N*u 5 - 848*N*u 6 + 6096*N - 1920*u 3^2 + 8448*u 3 - 4992*u 4 +
    2304*u 5 - 384*u 6 - 3456

theorem major2_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 2 =
      2*intensity n 1*major2 (n:ℝ) (sums w) := by
  rw [weighted,show 2+4=6 by rfl,show 2+2=4 by rfl,
    mixed6 _ (spectrum n 1),mixed4 _ (spectrum n 1),mixed2 _ (spectrum n 1)]
  simp only [power6,power4,power2,hw.1,hw.2,major2]
  have h2 := centerCoeff2 hn
  have h4 := centerCoeff4 hn
  have h6 := centerCoeff6 hn
  linear_combination
    (-(40*sums w 3^2 - 104*sums w 3 + 104*sums w 4 + 96*sums w 5 - 136*sums w 6))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h2 +
    (-(-80*sums w 3^2 + 184*sums w 3 - 78*sums w 4 - 240*sums w 5 + 240*sums w 6 - 26))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h4 +
    (-(40*sums w 3^2 - 80*sums w 3 + 144*sums w 5 - 120*sums w 6 + 16))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h6

def major3 (N : ℝ) (u : ℕ → ℝ) :=
  70*N^4*u 3*u 4 - 86*N^4*u 3 - 95*N^4*u 4 + 152*N^4*u 5 + 56*N^4*u 6 - 136*N^4*u 7 + 39*N^4 -
    420*N^3*u 3^2 - 560*N^3*u 3*u 4 + 1720*N^3*u 3 + 835*N^3*u 4 - 2356*N^3*u 5 + 140*N^3*u 6 +
    1280*N^3*u 7 - 639*N^3 + 4620*N^2*u 3^2 - 490*N^2*u 3*u 4 - 10990*N^2*u 3 + 590*N^2*u 4 +
    10336*N^2*u 5 - 6020*N^2*u 6 - 1400*N^2*u 7 + 3354*N^2 - 10920*N*u 3^2 + 4340*N*u 3*u 4 + 23900*N*u
    3 - 11440*N*u 4 - 8816*N*u 5 + 10360*N*u 6 - 1040*N*u 7 - 6384*N + 6720*u 3^2 - 3360*u 3*u 4 -
    16224*u 3 + 15360*u 4 - 7296*u 5 + 1344*u 6 - 384*u 7 + 3840

theorem major3_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 3 =
      2*intensity n 1*major3 (n:ℝ) (sums w) := by
  rw [weighted,show 3+4=7 by rfl,show 3+2=5 by rfl,
    mixed7 _ (spectrum n 1),mixed5 _ (spectrum n 1),mixed3 _ (spectrum n 1)]
  simp only [power7,power5,power3,hw.1,hw.2,major3]
  have h3 := centerCoeff3 hn
  have h5 := centerCoeff5 hn
  have h7 := centerCoeff7 hn
  linear_combination
    (-(280*sums w 3^2 - 700*sums w 3*sums w 4 + 172*sums w 3 + 900*sums w 4 - 760*sums w 5 - 952*sums w 6
      + 1232*sums w 7 - 172))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h3 +
    (-(-560*sums w 3^2 + 980*sums w 3*sums w 4 + 140*sums w 3 - 1130*sums w 4 + 456*sums w 5 + 1680*sums w
      6 - 1680*sums w 7 + 114))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h5 +
    (-(280*sums w 3^2 - 420*sums w 3*sums w 4 - 140*sums w 3 + 420*sums w 4 - 840*sums w 6 + 720*sums w 7
      - 20))*((n:ℝ)-2)*((n:ℝ)-8)*h7


end EK.Slice
