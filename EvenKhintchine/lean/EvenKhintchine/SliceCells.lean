import EvenKhintchine.SlicePoly
import EvenKhintchine.SlicePade

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def drift (q : ℝ) := 7/15+q/6

def reduced (l : Bool) (q r : ℝ) :=
  ((1+r)^2*lowerPoly l (1+2*r)*(q+1)*(q+2)-6*r*(q+1)*(q+2)+12*r*q*drift q)*
    denom q r+18*(1+q/2)*(r-1)^2

def bern00 (r : ℝ) := (r*(r*(4*r*(r*(2416*r + 13139) + 23990) + 729) - 124518) + 47821)/2500

private theorem bern00_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern00 r := by
  unfold bern00
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (191284*(1/2-r)^5 + (r-0)*(707384*(1/2-r)^4 + (r-0)*(917425*(1/2-r)^3 +
        (r-0)*(468791*(1/2-r)^2 + (r-0)*(71562*(1/2-r)^1 + (r-0)*(5304))))))/(625/2) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : r ≤ 3/4
  · have hl : 0 ≤ r-1/2 := by linarith
    have hu : 0 ≤ 3/4-r := by linarith
    have hp : 0 ≤ (84864*(3/4-r)^5 + (r-1/2)*(63984*(3/4-r)^4 + (r-1/2)*(349628*(3/4-r)^3 +
        (r-1/2)*(1738852*(3/4-r)^2 + (r-1/2)*(2279615*(3/4-r)^1 + (r-1/2)*(911875))))))/(625/4) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-3/4 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (911875*(1-r)^5 + (r-3/4)*(6839135*(1-r)^4 + (r-3/4)*(19976932*(1-r)^3 +
      (r-3/4)*(28322724*(1-r)^2 + (r-3/4)*(19534016*(1-r)^1 + (r-3/4)*(5261568))))))/(625/4) := by positivity
  convert! hp using 1
  ring

def bern01 (r : ℝ) := (r*(r*(2*r*(128*r*(302*r + 1699) + 419633) + 180979) - 970624) + 346031)/5000

private theorem bern01_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern01 r := by
  unfold bern01
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (1384124*(1/2-r)^5 + (r-0)*(4979372*(1/2-r)^4 + (r-0)*(6257227*(1/2-r)^3 +
        (r-0)*(3156322*(1/2-r)^2 + (r-0)*(646567*(1/2-r)^1 + (r-0)*(161888))))))/(625) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (161888*(1-r)^5 + (r-1/2)*(972313*(1-r)^4 + (r-1/2)*(4459306*(1-r)^3 +
      (r-1/2)*(10114137*(1-r)^2 + (r-1/2)*(10087224*(1-r)^1 + (r-1/2)*(3631632))))))/(625) := by positivity
  convert! hp using 1
  ring

def bern02 (r : ℝ) := (r*(r*(r*(2*r*(45904*r + 275009) + 1162171) + 525940) - 1281601) + 416420)/5000

private theorem bern02_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern02 r := by
  unfold bern02
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (3331360*(1/2-r)^5 + (r-0)*(11530396*(1/2-r)^4 + (r-0)*(13859864*(1/2-r)^3 +
        (r-0)*(6872987*(1/2-r)^2 + (r-0)*(1906175*(1/2-r)^1 + (r-0)*(716968))))))/(1250) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (716968*(1-r)^5 + (r-1/2)*(5263505*(1-r)^4 + (r-1/2)*(20302307*(1-r)^3 +
      (r-1/2)*(38987298*(1-r)^2 + (r-1/2)*(34926624*(1-r)^1 + (r-1/2)*(11718048))))))/(1250) := by positivity
  convert! hp using 1
  ring

def bern03 (r : ℝ) := (r*(r*(3*r*(2*r*(2416*r + 16763) + 83773) + 201314) - 291497) + 84426)/2500

private theorem bern03_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern03 r := by
  unfold bern03
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (675408*(1/2-r)^5 + (r-0)*(2211052*(1/2-r)^4 + (r-0)*(2492756*(1/2-r)^3 +
        (r-0)*(1217355*(1/2-r)^2 + (r-0)*(473899*(1/2-r)^1 + (r-0)*(217280))))))/(625) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (217280*(1-r)^5 + (r-1/2)*(1698901*(1-r)^4 + (r-1/2)*(6117363*(1-r)^3 +
      (r-1/2)*(10820198*(1-r)^2 + (r-1/2)*(9065920*(1-r)^1 + (r-1/2)*(2885088))))))/(625) := by positivity
  convert! hp using 1
  ring

theorem reduced0 {q r : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1) :
    0 ≤ reduced false q r := by
  have hd := sub_nonneg.mpr hu
  have h0 := bern00_nn hr ht
  have h1 := bern01_nn hr ht
  have h2 := bern02_nn hr ht
  have h3 := bern03_nn hr ht
  have h : 0 ≤ (1-q)^3*q^0*bern00 r +
      (1-q)^2*q^1*bern01 r +
      (1-q)^1*q^2*bern02 r +
      (1-q)^0*q^3*bern03 r := by positivity
  convert! h using 1
  simp [reduced,denom,drift,lowerPoly,shortA,bern00,bern01,bern02,bern03]
  ring

def bern10 (r : ℝ) := (r*(r*(2*r*(2*r*(2*r*(2*r*(2*r*(2*r*(7922*r + 37899) + 49559) - 542849) - 1765297) +
    1522917) + 13604473) + 4526925) - 25967940) + 8852981)/500000

private theorem bern10_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern10 r := by
  unfold bern10
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (35411924*(1/2-r)^9 + (r-0)*(266771436*(1/2-r)^8 + (r-0)*(863869149*(1/2-r)^7 +
        (r-0)*(1565689924*(1/2-r)^6 + (r-0)*(1731708324*(1/2-r)^5 + (r-0)*(1194749582*(1/2-r)^4 +
        (r-0)*(504349304*(1/2-r)^3 + (r-0)*(122815544*(1/2-r)^2 + (r-0)*(15597456*(1/2-r)^1 +
        (r-0)*(913632))))))))))/(15625/4) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (913632*(1-r)^9 + (r-1/2)*(847920*(1-r)^8 + (r-1/2)*(4819256*(1-r)^7 +
      (r-1/2)*(82113944*(1-r)^6 + (r-1/2)*(313285454*(1-r)^5 + (r-1/2)*(557795080*(1-r)^4 +
      (r-1/2)*(543867092*(1-r)^3 + (r-1/2)*(296824891*(1-r)^2 + (r-1/2)*(84384648*(1-r)^1 +
      (r-1/2)*(9692208))))))))))/(15625/4) := by positivity
  convert! hp using 1
  ring

def bern11 (r : ℝ) := (r*(r*(4*r*(r*(4*r*(r*(4*r*(r*(63376*r + 315075) + 249143) - 4295929) - 7898893) +
    8562855) + 58512508) + 82239587) - 201565226) + 61382791)/1000000

private theorem bern11_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern11 r := by
  unfold bern11
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (245531164*(1/2-r)^9 + (r-0)*(1806650024*(1/2-r)^8 + (r-0)*(5696317875*(1/2-r)^7 +
        (r-0)*(10029667245*(1/2-r)^6 + (r-0)*(10799365630*(1/2-r)^5 + (r-0)*(7378572298*(1/2-r)^4
        + (r-0)*(3286339806*(1/2-r)^3 + (r-0)*(1012328148*(1/2-r)^2 + (r-0)*(230611056*(1/2-r)^1 +
        (r-0)*(30979504))))))))))/(15625/2) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (30979504*(1-r)^9 + (r-1/2)*(327020016*(1-r)^8 + (r-1/2)*(1783599828*(1-r)^7 +
      (r-1/2)*(5876042682*(1-r)^6 + (r-1/2)*(12118986034*(1-r)^5 + (r-1/2)*(15882827838*(1-r)^4
      + (r-1/2)*(13157829197*(1-r)^3 + (r-1/2)*(6644198411*(1-r)^2 + (r-1/2)*(1860292568*(1-r)^1
      + (r-1/2)*(221629872))))))))))/(15625/2) := by positivity
  convert! hp using 1
  ring

def bern12 (r : ℝ) := (r*(r*(r*(4*r*(r*(4*r*(r*(4*r*(75259*r + 401631) + 1654319) - 4993045) - 45268513) +
    1796028) + 315809611) + 185290442) - 262671401) + 69059620)/1000000

private theorem bern12_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern12 r := by
  unfold bern12
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (552476960*(1/2-r)^9 + (r-0)*(3921607036*(1/2-r)^8 + (r-0)*(11854266612*(1/2-r)^7 +
        (r-0)*(19898743527*(1/2-r)^6 + (r-0)*(20454351422*(1/2-r)^5 + (r-0)*(13744271552*(1/2-r)^4
        + (r-0)*(6701054394*(1/2-r)^3 + (r-0)*(2725321908*(1/2-r)^2 + (r-0)*(866771520*(1/2-r)^1 +
        (r-0)*(139052144))))))))))/(15625) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (139052144*(1-r)^9 + (r-1/2)*(1636167072*(1-r)^8 + (r-1/2)*(8880486324*(1-r)^7 +
      (r-1/2)*(27818082846*(1-r)^6 + (r-1/2)*(54274140440*(1-r)^5 + (r-1/2)*(67889376906*(1-r)^4
      + (r-1/2)*(54336121975*(1-r)^3 + (r-1/2)*(26836467910*(1-r)^2 +
      (r-1/2)*(7435816000*(1-r)^1 + (r-1/2)*(885597408))))))))))/(15625) := by positivity
  convert! hp using 1
  ring

def bern13 (r : ℝ) := (r*(r*(3*r*(4*r*(r*(4*r*(r*(4*r*(3961*r + 24891) + 151373) - 247993) - 3440707) - 1048782)
    + 21793705) + 63326668) - 58284469) + 12617886)/500000

private theorem bern13_nn {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1) : 0 ≤ bern13 r := by
  unfold bern13
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (100943088*(1/2-r)^9 + (r-0)*(675349916*(1/2-r)^8 + (r-0)*(1895501496*(1/2-r)^7 +
        (r-0)*(2903313331*(1/2-r)^6 + (r-0)*(2708822086*(1/2-r)^5 + (r-0)*(1770975672*(1/2-r)^4 +
        (r-0)*(1058284034*(1/2-r)^3 + (r-0)*(617658020*(1/2-r)^2 + (r-0)*(246086592*(1/2-r)^1 +
        (r-0)*(42352240))))))))))/(15625/2) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ r-1/2 := by linarith
  have hu : 0 ≤ 1-r := by linarith
  have hp : 0 ≤ (42352240*(1-r)^9 + (r-1/2)*(516253728*(1-r)^8 + (r-1/2)*(2778995108*(1-r)^7 +
      (r-1/2)*(8487935222*(1-r)^6 + (r-1/2)*(16090163568*(1-r)^5 + (r-1/2)*(19595386834*(1-r)^4
      + (r-1/2)*(15333278659*(1-r)^3 + (r-1/2)*(7440672522*(1-r)^2 + (r-1/2)*(2036000096*(1-r)^1
      + (r-1/2)*(240553248))))))))))/(15625/2) := by positivity
  convert! hp using 1
  ring

theorem reduced1 {q r : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hr : 0 ≤ r) (ht : r ≤ 1) :
    0 ≤ reduced true q r := by
  have hd := sub_nonneg.mpr hu
  have h0 := bern10_nn hr ht
  have h1 := bern11_nn hr ht
  have h2 := bern12_nn hr ht
  have h3 := bern13_nn hr ht
  have h : 0 ≤ (1-q)^3*q^0*bern10 r +
      (1-q)^2*q^1*bern11 r +
      (1-q)^1*q^2*bern12 r +
      (1-q)^0*q^3*bern13 r := by positivity
  convert! h using 1
  simp [reduced,denom,drift,lowerPoly,longA,bern10,bern11,bern12,bern13]
  ring


end EK.Slice
