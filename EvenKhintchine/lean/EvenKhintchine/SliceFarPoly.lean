import EvenKhintchine.SlicePade

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 4600000
set_option maxRecDepth 4096

def farCoeff (q : ℝ) := 17/100*(2-q)
def allowance (q t : ℝ) := farCoeff q*t^2*(t^2-1/9)^2
def price (q t : ℝ) := (1-q)*t^2*(2+2*t)/9

def farPolynomial (q t : ℝ) :=
  denom q (t-1)*((q+1)*(q+2)/24*(allowance q t-price q t+tangent q t*t^4-4*t^3)-
    ((t-1)^2*(t-2)+t-(3+q)*t^2/2))+3*(1-q)*(t-1)^2*(t-2)^2

def far0 (t : ℝ) := t*(t*(t*(9*t*(t*(9*t*(34*t - 57) - 788) - 6016) + 161134) + 98083) - 388800)/24300 + 8

private theorem far0_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far0 t := by
  unfold far0
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (1718*(2-t)^7 + (t-1)*(42334*(2-t)^6 + (t-1)*(392206*(2-t)^5 + (t-1)*(1263838*(2-t)^4 +
        (t-1)*(1857373*(2-t)^3 + (t-1)*(1335259*(2-t)^2 + (t-1)*(449360*(2-t)^1 +
        (t-1)*(61980))))))))/(24300) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : t ≤ 3
  · have hl : 0 ≤ t-2 := by linarith
    have hu : 0 ≤ 3-t := by linarith
    have hp : 0 ≤ (61980*(3-t)^7 + (t-2)*(418360*(3-t)^6 + (t-2)*(1149259*(3-t)^5 + (t-2)*(1888017*(3-t)^4 +
        (t-2)*(2626414*(3-t)^3 + (t-2)*(3238750*(3-t)^2 + (t-2)*(2514270*(3-t)^1 +
        (t-2)*(809550))))))))/(24300) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-3 := by linarith
  have hp : 0 ≤ ((t-3)*((t-3)*((t-3)*(9*(t-3)*((t-3)*(9*(t-3)*(34*(t-3) + 657) + 47812) + 202079) +
      4187536) + 5153680) + 3152580) + 809550)/24300 := by positivity
  convert! hp using 1
  ring

def far1 (t : ℝ) := t*(t*(t*(9*t*(t*(9*t*(187*t - 248) - 4334) - 37089) + 917737) + 343282) - 1749600)/24300 +
    36

private theorem far1_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far1 t := by
  unfold far1
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (8471*(2-t)^7 + (t-1)*(204739*(2-t)^6 + (t-1)*(1770937*(2-t)^5 + (t-1)*(5400943*(2-t)^4 +
        (t-1)*(7392691*(2-t)^3 + (t-1)*(4747144*(2-t)^2 + (t-1)*(1320380*(2-t)^1 +
        (t-1)*(154800))))))))/(24300) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : t ≤ 3
  · have hl : 0 ≤ t-2 := by linarith
    have hu : 0 ≤ 3-t := by linarith
    have hp : 0 ≤ (154800*(3-t)^7 + (t-2)*(846820*(3-t)^6 + (t-2)*(1905784*(3-t)^5 + (t-2)*(4199949*(3-t)^4
        + (t-2)*(11572375*(3-t)^3 + (t-2)*(20116057*(3-t)^2 + (t-2)*(16975155*(3-t)^1 +
        (t-2)*(5460435))))))))/(24300) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-3 := by linarith
  have hp : 0 ≤ ((t-3)*((t-3)*((t-3)*(9*(t-3)*((t-3)*(9*(t-3)*(187*(t-3) + 3679) + 273577) + 1187016) +
      25495810) + 32934262) + 21247890) + 5460435)/24300 := by positivity
  convert! hp using 1
  ring

def far2 (t : ℝ) := t*(t*(3*t*(t*(27*t*(t*(102*t - 89) - 252) - 70418) + 177354) + 117103) - 829440)/6480 + 64

private theorem far2_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far2 t := by
  unfold far2
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (3832*(2-t)^7 + (t-1)*(95280*(2-t)^6 + (t-1)*(798220*(2-t)^5 + (t-1)*(2323936*(2-t)^4 +
        (t-1)*(2952745*(2-t)^3 + (t-1)*(1657927*(2-t)^2 + (t-1)*(357744*(2-t)^1 +
        (t-1)*(43660))))))))/(6480) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : t ≤ 3
  · have hl : 0 ≤ t-2 := by linarith
    have hu : 0 ≤ 3-t := by linarith
    have hp : 0 ≤ (43660*(3-t)^7 + (t-2)*(253496*(3-t)^6 + (t-2)*(1032439*(3-t)^5 + (t-2)*(4386685*(3-t)^4 +
        (t-2)*(12229616*(3-t)^3 + (t-2)*(18394636*(3-t)^2 + (t-2)*(13808784*(3-t)^1 +
        (t-2)*(4087944))))))))/(6480) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-3 := by linarith
  have hp : 0 ≤ ((t-3)*((t-3)*(3*(t-3)*((t-3)*(27*(t-3)*((t-3)*(102*(t-3) + 2053) + 17424) + 2105647) +
      5229948) + 21388756) + 14806824) + 4087944)/6480 := by positivity
  convert! hp using 1
  ring

def far3 (t : ℝ) := t*(t*(t*(9*t*(t*(9*t*(289*t - 90) - 5546) - 80088) + 1660609) + 191914) - 2177280)/19440 +
    56

private theorem far3_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far3 t := by
  unfold far3
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (9296*(2-t)^7 + (t-1)*(240832*(2-t)^6 + (t-1)*(1981864*(2-t)^5 + (t-1)*(5574016*(2-t)^4 +
        (t-1)*(6708307*(2-t)^3 + (t-1)*(3480136*(2-t)^2 + (t-1)*(758588*(2-t)^1 +
        (t-1)*(186480))))))))/(19440) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-2 := by linarith
  have hp : 0 ≤ ((t-2)*((t-2)*((t-2)*(9*(t-2)*((t-2)*(9*(t-2)*(289*(t-2) + 3956) + 203218) + 544132) +
      5840353) + 2844688) + 546772) + 186480)/19440 := by positivity
  convert! hp using 1
  ring

def far4 (t : ℝ) := t*(t*(t*(9*t*(t*(9*t*(629*t + 203) - 7738) - 216046) + 4126229) + 183923) - 4665600)/97200
    + 24

private theorem far4_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far4 t := by
  unfold far4
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (30688*(2-t)^7 + (t-1)*(625184*(2-t)^6 + (t-1)*(4622936*(2-t)^5 + (t-1)*(12575228*(2-t)^4
        + (t-1)*(15238388*(2-t)^3 + (t-1)*(8858789*(2-t)^2 + (t-1)*(3098020*(2-t)^1 +
        (t-1)*(981780))))))))/(97200) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-2 := by linarith
  have hp : 0 ≤ ((t-2)*((t-2)*((t-2)*(9*(t-2)*((t-2)*(9*(t-2)*(629*(t-2) + 9009) + 489710) + 1401274) +
      16947557) + 10888049) + 3774440) + 981780)/97200 := by positivity
  convert! hp using 1
  ring

def far5 (t : ℝ) := t*(t*(t*(9*t*(17*t*(9*t*(t + 1) - 2) - 7234) + 129617) + 17) - 129600)/16200 + 4

private theorem far5_nn {t : ℝ} (ht : 1 ≤ t) : 0 ≤ far5 t := by
  unfold far5
  by_cases hit1 : t ≤ 2
  · have hl : 0 ≤ t-1 := by linarith
    have hu : 0 ≤ 2-t := by linarith
    have hp : 0 ≤ (2176*(2-t)^7 + (t-1)*(30464*(2-t)^6 + (t-1)*(181832*(2-t)^5 + (t-1)*(470228*(2-t)^4 +
        (t-1)*(597926*(2-t)^3 + (t-1)*(416339*(2-t)^2 + (t-1)*(189220*(2-t)^1 +
        (t-1)*(55500))))))))/(16200) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ t-2 := by linarith
  have hp : 0 ≤ ((t-2)*((t-2)*((t-2)*(9*(t-2)*(17*(t-2)*(9*(t-2)*((t-2) + 15) + 862) + 44446) + 587969) +
      446519) + 199280) + 55500)/16200 := by positivity
  convert! hp using 1
  ring

theorem far_polynomial {q t : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (ht : 1 ≤ t) :
    0 ≤ farPolynomial q t := by
  have hd := sub_nonneg.mpr hu
  have h0 := far0_nn ht
  have h1 := far1_nn ht
  have h2 := far2_nn ht
  have h3 := far3_nn ht
  have h4 := far4_nn ht
  have h5 := far5_nn ht
  have h : 0 ≤ (1-q)^5*q^0*far0 t +
      (1-q)^4*q^1*far1 t +
      (1-q)^3*q^2*far2 t +
      (1-q)^2*q^3*far3 t +
      (1-q)^1*q^4*far4 t +
      (1-q)^0*q^5*far5 t := by positivity
  convert! h using 1
  unfold farPolynomial denom allowance price tangent farCoeff far0 far1 far2 far3 far4 far5
  ring


end EK.Slice
