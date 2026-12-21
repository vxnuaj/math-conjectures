import EvenKhintchine.SlicePowers

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

variable {n : ℕ} {w : Fin n → ℝ}

def major4 (N : ℝ) (u : ℕ → ℝ) :=
  70*N^5*u 4^2 - 181*N^5*u 4 + 208*N^5*u 6 - 136*N^5*u 8 + 39*N^5 - 520*N^4*u 3^2 - 560*N^4*u 3*u 4 +
    896*N^4*u 3*u 5 + 724*N^4*u 3 - 1050*N^4*u 4^2 + 3439*N^4*u 4 - 1248*N^4*u 5 - 3016*N^4*u 6 +
    1088*N^4*u 7 + 1144*N^4*u 8 - 897*N^4 + 8840*N^3*u 3^2 + 4480*N^3*u 3*u 4 - 11200*N^3*u 3*u 5 -
    11360*N^3*u 3 + 5950*N^3*u 4^2 - 21300*N^3*u 4 + 16656*N^3*u 5 + 10920*N^3*u 6 - 10240*N^3*u 7 -
    120*N^3*u 8 + 7374*N^3 - 47840*N^2*u 3^2 + 3920*N^2*u 3*u 4 + 38080*N^2*u 3*u 5 + 56480*N^2*u 3 -
    19950*N^2*u 4^2 + 46640*N^2*u 4 - 62016*N^2*u 5 + 2080*N^2*u 6 + 11200*N^2*u 7 - 2440*N^2*u 8 -
    26154*N^2 + 89440*N*u 3^2 - 34720*N*u 3*u 4 - 49280*N*u 3*u 5 - 102880*N*u 3 + 31780*N*u 4^2 -
    28184*N*u 4 + 69696*N*u 5 - 22048*N*u 6 + 8320*N*u 7 - 1424*N*u 8 + 39300*N - 49920*u 3^2 + 26880*u
    3*u 4 + 21504*u 3*u 5 + 59136*u 3 - 16800*u 4^2 - 9024*u 4 - 4608*u 5 - 9984*u 6 + 3072*u 7 - 384*u
    8 - 19872

theorem major4_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 4 =
      2*intensity n 1*major4 (n:ℝ) (sums w) := by
  rw [weighted,show 4+4=8 by rfl,show 4+2=6 by rfl,
    mixed8 _ (spectrum n 1),mixed6 _ (spectrum n 1),mixed4 _ (spectrum n 1)]
  simp only [power8,power6,power4,hw.1,hw.2,major4]
  have h2 := centerCoeff2 hn
  have h4 := centerCoeff4 hn
  have h6 := centerCoeff6 hn
  have h8 := centerCoeff8 hn
  linear_combination
    (-(1040*sums w 3^2 + 1120*sums w 3*sums w 4 - 1792*sums w 3*sums w 5 - 1448*sums w 3 - 1120*sums w 4^2
      + 1448*sums w 4 + 2496*sums w 5 - 3536*sums w 6 - 2176*sums w 7 + 3968*sums w 8))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h2 +
    (-(-2080*sums w 3^2 - 5600*sums w 3*sums w 4 + 6272*sums w 3*sums w 5 + 3528*sums w 3 + 3080*sums w
      4^2 - 806*sums w 4 - 8032*sums w 5 + 6240*sums w 6 + 9856*sums w 7 - 12096*sums w 8 - 362))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h4 +
    (-(1040*sums w 3^2 + 7840*sums w 3*sums w 4 - 7168*sums w 3*sums w 5 - 2752*sums w 3 - 3360*sums w 4^2
      - 1120*sums w 4 + 8224*sums w 5 - 3120*sums w 6 - 13440*sums w 7 + 13440*sums w 8 + 416))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h6 +
    (-(-3360*sums w 3*sums w 4 + 2688*sums w 3*sums w 5 + 672*sums w 3 + 1260*sums w 4^2 + 840*sums w 4 -
      2688*sums w 5 + 5760*sums w 7 - 5040*sums w 8 - 132))*((n:ℝ)-2)*((n:ℝ)-8)*h8

def major5 (N : ℝ) (u : ℕ → ℝ) :=
  2380*N^4*u 3*u 4 - 1344*N^4*u 3*u 6 - 1060*N^4*u 3 + 630*N^4*u 4^2 - 2016*N^4*u 4*u 5 - 1685*N^4*u 4
    + 2696*N^4*u 5 + 1904*N^4*u 6 - 4624*N^4*u 7 - 1224*N^4*u 8 + 3968*N^4*u 9 + 375*N^4 + 3360*N^3*u
    3^3 - 14280*N^3*u 3^2 - 19040*N^3*u 3*u 4 + 24192*N^3*u 3*u 5 - 7392*N^3*u 3*u 6 + 21200*N^3*u 3 +
    630*N^3*u 4^2 + 7056*N^3*u 4*u 5 + 11395*N^3*u 4 - 41788*N^3*u 5 + 8792*N^3*u 6 + 43520*N^3*u 7 -
    25416*N^3*u 8 - 6784*N^3*u 9 - 5445*N^3 - 20160*N^2*u 3^3 + 106680*N^2*u 3^2 - 16660*N^2*u 3*u 4 -
    84672*N^2*u 3*u 5 + 57792*N^2*u 3*u 6 - 112700*N^2*u 3 + 18270*N^2*u 4^2 - 22176*N^2*u 4*u 5 +
    2540*N^2*u 4 + 153088*N^2*u 5 - 117992*N^2*u 6 - 47600*N^2*u 7 + 59976*N^2*u 8 - 896*N^2*u 9 +
    24510*N^2 + 36960*N*u 3^3 - 220080*N*u 3^2 + 147560*N*u 3*u 4 + 84672*N*u 3*u 5 - 101472*N*u 3*u 6 +
    208120*N*u 3 - 68670*N*u 4^2 + 47376*N*u 4*u 5 - 74920*N*u 4 - 171488*N*u 5 + 205072*N*u 6 -
    35360*N*u 7 - 13896*N*u 8 - 2624*N*u 9 - 41250*N - 20160*u 3^3 + 127680*u 3^2 - 114240*u 3*u 4 -
    24192*u 3*u 5 + 52416*u 3*u 6 - 118080*u 3 + 49140*u 4^2 - 30240*u 4*u 5 + 75480*u 4 + 21792*u 5 -
    38976*u 6 - 13056*u 7 + 10800*u 8 - 384*u 9 + 22020

theorem major5_law (hn : 10 ≤ n) (hw : Normal w) :
    ((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*weighted w 1 5 =
      2*intensity n 1*major5 (n:ℝ) (sums w) := by
  rw [weighted,show 5+4=9 by rfl,show 5+2=7 by rfl,
    mixed9 _ (spectrum n 1),mixed7 _ (spectrum n 1),mixed5 _ (spectrum n 1)]
  simp only [power9,power7,power5,hw.1,hw.2,major5]
  have h3 := centerCoeff3 hn
  have h5 := centerCoeff5 hn
  have h7 := centerCoeff7 hn
  have h9 := centerCoeff9 hn
  linear_combination
    (-(-2240*sums w 3^3 + 9520*sums w 3^2 - 23800*sums w 3*sums w 4 - 16128*sums w 3*sums w 5 + 25536*sums
      w 3*sums w 6 + 2120*sums w 3 - 10080*sums w 4^2 + 26208*sums w 4*sums w 5 + 18240*sums w 4 -
      13480*sums w 5 - 35056*sums w 6 + 41888*sums w 7 + 35712*sums w 8 - 56320*sums w 9 - 2120))*((n:ℝ)-2)*((n:ℝ)-4)*((n:ℝ)-6)*((n:ℝ)-8)*h3 +
    (-(6720*sums w 3^3 - 25760*sums w 3^2 + 33320*sums w 3*sums w 4 + 56448*sums w 3*sums w 5 - 63168*sums
      w 3*sums w 6 + 4760*sums w 3 + 27720*sums w 4^2 - 58464*sums w 4*sums w 5 - 30662*sums w 4 +
      4056*sums w 5 + 79968*sums w 6 - 57120*sums w 7 - 108864*sums w 8 + 129024*sums w 9 + 2022))*((n:ℝ)-2)*((n:ℝ)-6)*((n:ℝ)-8)*h5 +
    (-(-6720*sums w 3^3 + 22960*sums w 3^2 - 14280*sums w 3*sums w 4 - 64512*sums w 3*sums w 5 +
      60480*sums w 3*sums w 6 - 7448*sums w 3 - 30240*sums w 4^2 + 54432*sums w 4*sums w 5 + 20328*sums w
      4 + 10080*sums w 5 - 68880*sums w 6 + 24480*sums w 7 + 120960*sums w 8 - 120960*sums w 9 - 680))*((n:ℝ)-2)*((n:ℝ)-8)*h7 +
    (-(2240*sums w 3^3 - 6720*sums w 3^2 + 24192*sums w 3*sums w 5 - 20160*sums w 3*sums w 6 + 2688*sums w
      3 + 11340*sums w 4^2 - 18144*sums w 4*sums w 5 - 4536*sums w 4 - 6048*sums w 5 + 20160*sums w 6 -
      45360*sums w 8 + 40320*sums w 9 + 28))*((n:ℝ)-2)*h9


end EK.Slice
