import EvenKhintchine.SliceOuter0
import EvenKhintchine.SliceFarPoly
import EvenKhintchine.SliceBudget

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 26000000
set_option maxRecDepth 4096

def outDen (N : ℝ) := (N-3)*(N-4)*(N-5)
def expense (q k X Y Z : ℝ) :=
  -(1-q)*k^2*X-(1-q)*(2-q)*k*Y/5+farCoeff q*Z
def ceiling (q k L H : ℝ) :=
  (-(1-q)*k^2+5*farCoeff q)*H+3/4*k^4*L

def outerDiff (N k q : ℝ) (u : ℕ → ℝ) :=
  outDen N*ceiling q k (1-u 3) (initial N (1-u 3) (1-u 4))-
    expense q k (outer0 N k u) (outer1 N k u) (outer2 N k u)

def three0 (x q : ℝ) :=
  (1-q)^0*q^2*(68*(11*x + 24)/5) +
    (1-q)^1*q^1*(3*(6281*x + 3264)/10) +
    (1-q)^2*q^0*(136*(11*x + 24)/5)

def three1 (x q : ℝ) :=
  (1-q)^0*q^2*(17*x^2*(x + 4)/5) +
    (1-q)^1*q^1*(3*x*(34*x*(x + 4) + 4785)/10) +
    (1-q)^2*q^0*(34*x^2*(x + 4)/5)

def three2 (x q : ℝ) :=
  (1-q)^0*q^2*((x*(x*(2*x*(272*x + 10563) + 170279) + 39430) + 120816)/400) +
    (1-q)^1*q^1*((x*(x*(x*(816*x + 26083) + 167991) + 285804) + 141264)/200) +
    (1-q)^2*q^0*((x*(x*(2*x*(544*x + 12891) + 137623) + 214694) + 744)/400)

def three3 (x q : ℝ) :=
  (1-q)^0*q^2*(x*(15777*x + 54826)/400) +
    (1-q)^1*q^1*(x^2*(1549*x + 18273)/200) +
    (1-q)^2*q^0*((x*(18609*x + 90602) + 39768)/400)

def three4 (x q : ℝ) :=
  (1-q)^0*q^2*(3*(4012*x + 1677)/50) +
    (1-q)^1*q^1*(459/25) +
    (1-q)^2*q^0*(0)

def three5 (x q : ℝ) :=
  (1-q)^0*q^2*(x^2*(6755*x + 8976)/400) +
    (1-q)^1*q^1*(9*x^2*(54*x + 457)/25) +
    (1-q)^2*q^0*(x*(x*(13195*x + 95712) + 43584)/400)

def three6 (x q : ℝ) :=
  (1-q)^0*q^2*((11*x*(x*(2477*x + 22602) + 42084) + 799752)/800) +
    (1-q)^1*q^1*((x*(x*(12427*x + 118479) + 386724) + 500724)/200) +
    (1-q)^2*q^0*((x*(x*(26999*x + 246894) + 899532) + 1083600)/800)

def three7 (x q : ℝ) :=
  (1-q)^0*q^2*((5123*x^3 + 175176)/800) +
    (1-q)^1*q^1*(9*(1186*x + 3717)/50) +
    (1-q)^2*q^0*(97*(43*x^3 + 2304)/800)

theorem three_cert {u : ℕ → ℝ}
    (h : Region (1-u 3) (1-u 4) (u 3-u 5) (u 4-u 6))
    {x q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hx : 0 ≤ x) :
    0 ≤ outerDiff (7+x) 3 q u := by
  have hd := sub_nonneg.mpr hu
  have h0 : 0 ≤ three0 x q := by unfold three0;positivity
  have h1 : 0 ≤ three1 x q := by unfold three1;positivity
  have h2 : 0 ≤ three2 x q := by unfold three2;positivity
  have h3 : 0 ≤ three3 x q := by unfold three3;positivity
  have h4 : 0 ≤ three4 x q := by unfold three4;positivity
  have h5 : 0 ≤ three5 x q := by unfold three5;positivity
  have h6 : 0 ≤ three6 x q := by unfold three6;positivity
  have h7 : 0 ≤ three7 x q := by unfold three7;positivity
  have v0 := mul_nonneg h0 h.c0
  have v1 := mul_nonneg h1 h.c1
  have v2 := mul_nonneg h2 h.c2
  have v3 := mul_nonneg h3 h.c3
  have v4 := mul_nonneg h4 h.c4
  have v5 := mul_nonneg h5 h.c5
  have v6 := mul_nonneg h6 h.c6
  have v7 := mul_nonneg h7 h.c7
  unfold outerDiff outDen outer0 outer1 outer2 expense ceiling farCoeff initial
  unfold three0 at v0
  unfold three1 at v1
  unfold three2 at v2
  unfold three3 at v3
  unfold three4 at v4
  unfold three5 at v5
  unfold three6 at v6
  unfold three7 at v7
  linear_combination
    v0 +
    v1 +
    v2 +
    v3 +
    v4 +
    v5 +
    v6 +
    v7

def tail0 (x y q : ℝ) :=
  (1-q)^0*q^2*(x*(15*x*(y*(y*(15*y^3 + 14182) + 31331) + 544) + y*(5*y*(3*y*(15*y^3 + 23464) + 3808) +
      1664934) + 149600)/200 + 87*y^6/8 + 5217) +
    (1-q)^1*q^1*((2*x*(30*x*(25*x*y*(y^2 + 25) + 17*y*(y + 7) + 204) + y*(10*y*(21827*y + 1428) + 1206213) +
      758167) + 2375*y^6)/100) +
    (1-q)^2*q^0*(x*(x*(y*(y*(45*y^3 + 272) + 1904) + 3264)/40 + y*(y*(y*(45*y^3 + 544) + 7616) + 36448)/40 +
      1496))

def tail1 (x y q : ℝ) :=
  (1-q)^0*q^2*(x*(5*x*(136*x + y*(5*y*(9*y^3 + 8482) + 93041)) + y*(25*y^2*(9*y^3 + 14024) + 1573814))/200 +
      87*y^6/8 + 5217) +
    (1-q)^1*q^1*((2*x*(30*x^2*(25*y*(y^2 + 25) + 17) + 11*y*(19750*y^2 + 103443) + 645967) + 2375*y^6)/100) +
    (1-q)^2*q^0*(x*(x*(272*x + 45*y^5) + 45*y^6)/40)

def tail2 (x y q : ℝ) :=
  (1-q)^0*q^2*((x*(3*x*(x*(544*x + y*(175*y*(y*(y + 20) + 150) + 89676) + 102726) + 3*y*(y*(25*y*(y*(6*y +
      161) + 1470) + 143248) + 324326) + 942759) + y*(y*(6*y*(25*y*(3*y*(3*y + 91) + 2926) + 354068)
      + 7140115) + 10785612) + 2724050) + y*(3*y*(y*(y*(25*y*(y*(7*y + 174) + 2492) + 419086) +
      1430850) + 3901071) + 14911762) + 6896880)/1200) +
    (1-q)^1*q^1*((x*(x*(3*x*(816*x + y*(5*y*(5*y*(7*y + 120) + 5226) + 77064) + 119363) + y*(y*(5*y*(5*y*(63*y
      + 1433) + 64334) + 1188078) + 3150107) + 2717301) + y*(y*(y*(25*y*(y*(63*y + 1606) + 16812) +
      1873572) + 6409695) + 8334168) + 4855140) + 5*y^2*(y*(y*(y*(15*y*(7*y + 166) + 35212) +
      230838) + 697440) + 1551450) + 6604920)/600) +
    (1-q)^2*q^0*((x*(x*(3*x*(1088*x + y*(5*y*(35*y*(y + 20) + 5154) + 87052) + 99702) + y*(y*(5*y*(5*y*(54*y +
      1417) + 62086) + 1056684) + 2757051) + 2166693) + 2*y^3*(25*y*(y*(27*y + 787) + 8010) +
      799128)) + 5*y*(y*(y*(y*(y*(5*y*(21*y + 577) + 32708) + 201882) + 743865) + 1652665) +
      2053162) + 5413560)/1200)

def tail3 (x y q : ℝ) :=
  (1-q)^0*q^2*((x*(3*x*(25*x*y*(y*(y*(y + 20) + 150) + 500) + 75*y^3*(23*y + 210) + 138721) +
      y^2*(150*y^2*(39*y + 418) + 1108873) + 1272062) + y*(3*y*(y^2*(25*y*(y^2 + 356) + 59646) +
      540121) + 2015662))/1200) +
    (1-q)^1*q^1*(x*(x*(3*x*(25*y^2*(y^2 + 150) + 15149) + y*(25*y^2*(y*(9*y + 215) + 2050) + 570281) + 524307)
      + y^2*(5*y^2*(5*y*(9*y + 250) + 14364) + 1462767))/600 + y*(y^3*(5*y*(15*y^2 + 6364) + 231912)
      + 3258918)/600 + 2991) +
    (1-q)^2*q^0*((x*(x*(75*x*y*(y*(y*(y + 20) + 150) + 500) + y*(25*y^2*(223*y + 2210) + 656733) + 614451) +
      10*y^4*(665*y + 8118) + 2336724) + y*(y*(y*(y*(5*y*(5*y*(3*y + 103) + 7436) + 289446) +
      1304739) + 3395771) + 4715774) + 2689800)/1200)

def tail4 (x y q : ℝ) :=
  (1-q)^0*q^2*(51*x*(21*x + 62*y^2 + 566)/25) +
    (1-q)^1*q^1*(y*(95936*x*y + 16*y^3*(10*y + 37) + 2113803)/400) +
    (1-q)^2*q^0*((3*x*(y*(236419*y + 304818) + 260708) + 64*y*(y*(y*(y*(10*y + 139) + 696) + 1469) + 1046))/800)

def tail5 (x y q : ℝ) :=
  (1-q)^0*q^2*((47555*x^3 + y*(y*(y*(816*y + 715391) + 57936) + 125664) + 97920)/400) +
    (1-q)^1*q^1*((16*x*(x*(2*x*(10*y*(y + 10) + 403) + 2*y*(5*y*(6*y + 3095) + 1029) + 3537) + 30*y^4) +
      y*(2*y*(993289*y + 2493171) + 2348395) + 197760)/400) +
    (1-q)^2*q^0*((x*(2*x*(5*x*(128*y*(y + 10) + 12847) + 2*y*(5*y*(192*y + 29635) + 55776) + 181728) +
      y*(y*(960*y*(2*y + 1105) + 4397651) + 7247410)) + 7680)/800)

def tail6 (x y q : ℝ) :=
  (1-q)^0*q^2*(x*(3*x*(x*(350*y*(y*(y*(y + 20) + 150) + 500) + 231247) + 6*y*(y*(25*y*(y*(6*y + 161) + 1470)
      + 143248) + 324326) + 1940462) + 2*y*(y*(6*y*(25*y*(3*y*(3*y + 91) + 2926) + 356244) +
      7566067) + 11799900) + 13102180)/2400 + y*(3*y*(y*(2*y*(25*y*(y*(7*y + 174) + 2492) + 419358)
      + 3573283) + 7840766) + 30074852)/2400 + 5829) +
    (1-q)^1*q^1*(x*(x*(3*x*(5*y*(y*(5*y*(7*y + 120) + 5258) + 15080) + 108267) + y*(y*(5*y*(5*y*(63*y + 1433) +
      64622) + 1569918) + 3225203) + 2848701) + y*(y*(y*(5*y*(5*y*(63*y + 1606) + 84204) + 1899636)
      + 6964863) + 9968400) + 7580172)/600 + y*(y*(y*(10*y*(5*y*(3*y*(7*y + 166) + 7052) + 230526) +
      9903291) + 22784949) + 12632610)/1200 + 11013) +
    (1-q)^2*q^0*((x*(x*(3*x*(10*y*(y*(35*y*(y + 20) + 5282) + 17820) + 236119) + 2*y*(y*(5*y*(5*y*(54*y + 1417)
      + 63238) + 1542969) + 3125979) + 5547786) + y*(y*(4*y*(5*y*(5*y*(27*y + 787) + 40338) +
      1222944) + 10916325) + 19945710) + 11330310) + 10*y*(y*(y*(y*(5*y*(y*(21*y + 577) + 6580) +
      203898) + 748089) + 1634521) + 1972714) + 10066800)/2400)

def tail7 (x y q : ℝ) :=
  (1-q)^0*q^2*((x*(x*(45923*x + 1632*y*(y + 7)) + 1632*y*(2*y^2 + 161)) + 703967*y^3)/800) +
    (1-q)^1*q^1*((16*x*(15193*x*y^2 + y*(36*y^2 + 19933) + 39049) + y^2*(987433*y + 2446987))/400) +
    (1-q)^2*q^0*(x*(x*(44971*x + 271774*y^2) + y*(y*(519648*y + 1833701) + 3391182) + 260650)/800)

theorem tail_cert {u : ℕ → ℝ}
    (h : Region (1-u 3) (1-u 4) (u 3-u 5) (u 4-u 6))
    {x y q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ outerDiff (7+x+y) (5+y) q u := by
  have hd := sub_nonneg.mpr hu
  have h0 : 0 ≤ tail0 x y q := by unfold tail0;positivity
  have h1 : 0 ≤ tail1 x y q := by unfold tail1;positivity
  have h2 : 0 ≤ tail2 x y q := by unfold tail2;positivity
  have h3 : 0 ≤ tail3 x y q := by unfold tail3;positivity
  have h4 : 0 ≤ tail4 x y q := by unfold tail4;positivity
  have h5 : 0 ≤ tail5 x y q := by unfold tail5;positivity
  have h6 : 0 ≤ tail6 x y q := by unfold tail6;positivity
  have h7 : 0 ≤ tail7 x y q := by unfold tail7;positivity
  have v0 := mul_nonneg h0 h.c0
  have v1 := mul_nonneg h1 h.c1
  have v2 := mul_nonneg h2 h.c2
  have v3 := mul_nonneg h3 h.c3
  have v4 := mul_nonneg h4 h.c4
  have v5 := mul_nonneg h5 h.c5
  have v6 := mul_nonneg h6 h.c6
  have v7 := mul_nonneg h7 h.c7
  unfold outerDiff outDen outer0 outer1 outer2 expense ceiling farCoeff initial
  unfold tail0 at v0
  unfold tail1 at v1
  unfold tail2 at v2
  unfold tail3 at v3
  unfold tail4 at v4
  unfold tail5 at v5
  unfold tail6 at v6
  unfold tail7 at v7
  linear_combination
    v0 +
    v1 +
    v2 +
    v3 +
    v4 +
    v5 +
    v6 +
    v7


end EK.Slice
