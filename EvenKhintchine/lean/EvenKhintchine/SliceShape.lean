import EvenKhintchine.SlicePoly

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def qderiv (f g : ℝ → ℝ) (x : ℝ) := 4*f x+(x^3-x)*g x
def lowerQ (l : Bool) (y : ℝ) := lowerPoly l y+1/4
def upperQ (l : Bool) (y : ℝ) := upperPoly l y

def dshortA (y : ℝ) := (2416*y + 4683)/10000

theorem shortA_deriv (y : ℝ) : HasDerivAt (lowerQ false) (dshortA y) y := by
  convert! (((((hasDerivAt_id' y).const_mul 4683).const_add (-3070)).add
      (((hasDerivAt_id' y).pow 2).const_mul 1208)).div_const 10000).add_const (1/4) using 1
  norm_num [dshortA]
  ring

theorem shortA_slope (y : ℝ) (hy : 1 ≤ y) (hv : y ≤ 3) :
    0 ≤ qderiv (lowerQ false) dshortA y := by
  simp only [qderiv,lowerQ,lowerPoly,Bool.false_eq_true,↓reduceIte,shortA,dshortA]
  have hl : 0 ≤ y-1 := by linarith
  have hu : 0 ≤ 3-y := by linarith
  have hp : 0 ≤ (5321*(3-y)^4 + (y-1)*(42581*(3-y)^3 + (y-1)*(126778*(3-y)^2 + (y-1)*(175791*(3-y)^1 +
      (y-1)*(95937)))))/(40000) := by positivity
  convert! hp using 1
  ring

theorem shortA_beyond (y : ℝ) (hy : 3 ≤ y) :
    0 ≤ weight y*lowerQ false y-(weight 3*lowerQ false 3/3^4)*y^4 := by
  simp only [weight,lowerQ,lowerPoly,Bool.false_eq_true,↓reduceIte,shortA]
  have hz : 0 ≤ y-3 := by linarith
  have hp : 0 ≤ (y-3)*((y-3)*((y-3)*((y-3)*(27*(y-3)*(1208*(y-3) + 26427) + 5699665) + 21538128) +
      39149028) + 27629856)/270000 := by positivity
  convert! hp using 1
  ring


def dlongA (y : ℝ) := (11883*y^5 - 14180*y^4 - 207308*y^3 + 77499*y^2 + 909600*y + 377540)/1000000

theorem longA_deriv (y : ℝ) : HasDerivAt (lowerQ true) (dlongA y) y := by
  convert! (((((((((hasDerivAt_id' y).const_mul 3775400).const_add (-8790000)).add
      (((hasDerivAt_id' y).pow 2).const_mul 4548000)).add
      (((hasDerivAt_id' y).pow 3).const_mul 258330)).sub
      (((hasDerivAt_id' y).pow 4).const_mul 518270)).sub
      (((hasDerivAt_id' y).pow 5).const_mul 28360)).add
      (((hasDerivAt_id' y).pow 6).const_mul 19805)).div_const 10000000).add_const (1/4) using 1
  norm_num [dlongA]
  ring

theorem longA_slope (y : ℝ) (hy : 1 ≤ y) (hv : y ≤ 3) :
    0 ≤ qderiv (lowerQ true) dlongA y := by
  simp only [qderiv,lowerQ,lowerPoly,↓reduceIte,longA,dlongA]
  have hl : 0 ≤ y-1 := by linarith
  have hu : 0 ≤ 3-y := by linarith
  have hp : 0 ≤ (352981*(3-y)^8 + (y-1)*(9754052*(3-y)^7 + (y-1)*(68888052*(3-y)^6 +
      (y-1)*(231415720*(3-y)^5 + (y-1)*(428262970*(3-y)^4 + (y-1)*(441917060*(3-y)^3 +
      (y-1)*(232671644*(3-y)^2 + (y-1)*(48615760*(3-y)^1 + (y-1)*(3047969)))))))))/(128000000) := by positivity
  convert! hp using 1
  ring

theorem longA_beyond (y : ℝ) (hy : 3 ≤ y) :
    0 ≤ weight y*lowerQ true y-(weight 3*lowerQ true 3/3^4)*y^4 := by
  simp only [weight,lowerQ,lowerPoly,↓reduceIte,longA]
  by_cases hit1 : y ≤ 7/2
  · have hl : 0 ≤ y-3 := by linarith
    have hu : 0 ≤ 7/2-y := by linarith
    have hp : 0 ≤ ((y-3)*(1348323950592*(7/2-y)^9 + (y-3)*(11384874169344*(7/2-y)^8 +
        (y-3)*(41929579230720*(7/2-y)^7 + (y-3)*(88065140979520*(7/2-y)^6 +
        (y-3)*(115660035336192*(7/2-y)^5 + (y-3)*(97843336899408*(7/2-y)^4 +
        (y-3)*(52839713335952*(7/2-y)^3 + (y-3)*(17367140598468*(7/2-y)^2 +
        (y-3)*(3116199498852*(7/2-y)^1 + (y-3)*(233359026409)))))))))))/(162000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ 15/4
  · have hl : 0 ≤ y-7/2 := by linarith
    have hu : 0 ≤ 15/4-y := by linarith
    have hp : 0 ≤ (238959643042816*(15/4-y)^10 + (y-7/2)*(1988900502230016*(15/4-y)^9 +
        (y-7/2)*(7101480915227904*(15/4-y)^8 + (y-7/2)*(14132002427442176*(15/4-y)^7 +
        (y-7/2)*(17064023262662784*(15/4-y)^6 + (y-7/2)*(12927105572475264*(15/4-y)^5 +
        (y-7/2)*(6612964484782624*(15/4-y)^4 + (y-7/2)*(3131705548416576*(15/4-y)^3 +
        (y-7/2)*(1805858468284500*(15/4-y)^2 + (y-7/2)*(794392227216180*(15/4-y)^1 +
        (y-7/2)*(150819504100425)))))))))))/(162000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ 4
  · have hl : 0 ≤ y-15/4 := by linarith
    have hu : 0 ≤ 4-y := by linarith
    have hp : 0 ≤ (150819504100425*(4-y)^10 + (y-15/4)*(2221997854792320*(4-y)^9 +
        (y-15/4)*(14654309116469760*(4-y)^8 + (y-15/4)*(56156273161413504*(4-y)^7 +
        (y-15/4)*(137947192342969600*(4-y)^6 + (y-15/4)*(227103546967388160*(4-y)^5 +
        (y-15/4)*(254279442520940544*(4-y)^4 + (y-15/4)*(191648515860955136*(4-y)^3 +
        (y-15/4)*(93262606058913792*(4-y)^2 + (y-15/4)*(26513629035626496*(4-y)^1 +
        (y-15/4)*(3349593337102336)))))))))))/(162000000) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ y-4 := by linarith
  have hp : 0 ≤ ((y-4)*((y-4)*((y-4)*((y-4)*(81*(y-4)*((y-4)*((y-4)*((y-4)*((y-4)*(3961*(y-4) + 152768) +
      2536152) + 23645986) + 135349789) + 488002004) + 88516343434) + 116753404546) +
      81964796568) + 26635377256) + 3194421136)/162000000 := by positivity
  convert! hp using 1
  ring


def dshortB (y : ℝ) := (207*y + 548)/2500

theorem shortB_deriv (y : ℝ) : HasDerivAt (upperQ false) (dshortB y) y := by
  convert! ((((hasDerivAt_id' y).const_mul 2192).const_add 3010).add
      (((hasDerivAt_id' y).pow 2).const_mul 414)).div_const 10000 using 1
  norm_num [dshortB]
  ring

theorem shortB_slope (y : ℝ) (hy : 1 ≤ y) :
    0 ≤ qderiv (upperQ false) dshortB y := by
  simp only [qderiv,upperQ,upperPoly,Bool.false_eq_true,↓reduceIte,shortB,dshortB]
  have hz : 0 ≤ y-1 := by linarith
  have hp : 0 ≤ ((y-1)*((y-1)*((y-1)*(207*(y-1) + 1376) + 3093) + 4530) + 5616)/2500 := by positivity
  convert! hp using 1
  ring

theorem shortB_at (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ upperQ false (1+2*r)*(1+r)^2-4*r := by
  change 0 ≤ shortB (1+2*r)*(1+r)^2-4*r
  unfold shortB
  by_cases hit1 : r ≤ 1/4
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/4-r := by linarith
    have hp : 0 ≤ (179712*(1/4-r)^4 + (r-0)*(537024*(1/4-r)^3 + (r-0)*(571504*(1/4-r)^2 +
        (r-0)*(255460*(1/4-r)^1 + (r-0)*(41475)))))/(1250) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : r ≤ 1/2
  · have hl : 0 ≤ r-1/4 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (41475*(1/2-r)^4 + (r-1/4)*(76340*(1/2-r)^3 + (r-1/4)*(34144*(1/2-r)^2 +
        (r-1/4)*(10672*(1/2-r)^1 + (r-1/4)*(11600)))))/(1250) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : r ≤ 1
  · have hl : 0 ≤ r-1/2 := by linarith
    have hu : 0 ≤ 1-r := by linarith
    have hp : 0 ≤ (725*(1-r)^4 + (r-1/2)*(7366*(1-r)^3 + (r-1/2)*(35680*(1-r)^2 + (r-1/2)*(55328*(1-r)^1 +
        (r-1/2)*(26496)))))/(1250) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ r-1 := by linarith
  have hp : 0 ≤ ((r-1)*((r-1)*((r-1)*(207*(r-1) + 1997) + 7168) + 6332) + 1656)/1250 := by positivity
  convert! hp using 1
  ring


def dlongB (y : ℝ) := (15192*y^5 - 1725*y^4 - 284480*y^3 - 130905*y^2 + 1290700*y + 1270200)/5000000

theorem longB_deriv (y : ℝ) : HasDerivAt (upperQ true) (dlongB y) y := by
  convert! ((((((((hasDerivAt_id' y).const_mul 2540400).const_add 1458000).add
      (((hasDerivAt_id' y).pow 2).const_mul 1290700)).sub
      (((hasDerivAt_id' y).pow 3).const_mul 87270)).sub
      (((hasDerivAt_id' y).pow 4).const_mul 142240)).sub
      (((hasDerivAt_id' y).pow 5).const_mul 690)).add
      (((hasDerivAt_id' y).pow 6).const_mul 5064)).div_const 10000000 using 1
  norm_num [dlongB]
  ring

theorem longB_slope (y : ℝ) (hy : 1 ≤ y) :
    0 ≤ qderiv (upperQ true) dlongB y := by
  simp only [qderiv,upperQ,upperPoly,↓reduceIte,longB,dlongB]
  by_cases hit1 : y ≤ 5/2
  · have hl : 0 ≤ y-1 := by linarith
    have hu : 0 ≤ 5/2-y := by linarith
    have hp : 0 ≤ (432124928*(5/2-y)^8 + (y-1)*(4286048512*(5/2-y)^7 + (y-1)*(18618520256*(5/2-y)^6 +
        (y-1)*(45915088480*(5/2-y)^5 + (y-1)*(69476917400*(5/2-y)^4 + (y-1)*(64973219740*(5/2-y)^3
        + (y-1)*(35898902450*(5/2-y)^2 + (y-1)*(10463496475*(5/2-y)^1 +
        (y-1)*(1228000625)))))))))/(5467500000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ 13/4
  · have hl : 0 ≤ y-5/2 := by linarith
    have hu : 0 ≤ 13/4-y := by linarith
    have hp : 0 ≤ (157184080000*(13/4-y)^8 + (y-5/2)*(1216545185600*(13/4-y)^7 +
        (y-5/2)*(4019892287200*(13/4-y)^6 + (y-5/2)*(7365490169360*(13/4-y)^5 +
        (y-5/2)*(8127918615400*(13/4-y)^4 + (y-5/2)*(5488981860380*(13/4-y)^3 +
        (y-5/2)*(2204519312122*(13/4-y)^2 + (y-5/2)*(487546963739*(13/4-y)^1 +
        (y-5/2)*(49058190583)))))))))/(2733750000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ 4
  · have hl : 0 ≤ y-13/4 := by linarith
    have hu : 0 ≤ 4-y := by linarith
    have hp : 0 ≤ (49058190583*(4-y)^8 + (y-13/4)*(297384085589*(4-y)^7 + (y-13/4)*(873379165072*(4-y)^6 +
        (y-13/4)*(1989374312192*(4-y)^5 + (y-13/4)*(3941282344960*(4-y)^4 +
        (y-13/4)*(5707652109056*(4-y)^3 + (y-13/4)*(5143802011648*(4-y)^2 +
        (y-13/4)*(2534244122624*(4-y)^1 + (y-13/4)*(521141223424)))))))))/(2733750000) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ y-4 := by linarith
  have hp : 0 ≤ ((y-4)*((y-4)*((y-4)*((y-4)*((y-4)*((y-4)*(3*(y-4)*(5064*(y-4) + 161473) + 6468172) +
      46788912) + 197565580) + 486085893) + 649755016) + 399142008) + 95423808)/5000000 := by positivity
  convert! hp using 1
  ring

theorem longB_at (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ upperQ true (1+2*r)*(1+r)^2-4*r := by
  change 0 ≤ longB (1+2*r)*(1+r)^2-4*r
  unfold longB
  by_cases hit1 : r ≤ 1/2
  · have hl : 0 ≤ r-0 := by linarith
    have hu : 0 ≤ 1/2-r := by linarith
    have hp : 0 ≤ (10127928*(1/2-r)^8 + (r-0)*(59787280*(1/2-r)^7 + (r-0)*(146585906*(1/2-r)^6 +
        (r-0)*(192670826*(1/2-r)^5 + (r-0)*(147024475*(1/2-r)^4 + (r-0)*(67355931*(1/2-r)^3 +
        (r-0)*(19826160*(1/2-r)^2 + (r-0)*(4381172*(1/2-r)^1 + (r-0)*(633272)))))))))/(78125) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : r ≤ 1
  · have hl : 0 ≤ r-1/2 := by linarith
    have hu : 0 ≤ 1-r := by linarith
    have hp : 0 ≤ (633272*(1-r)^8 + (r-1/2)*(5751180*(1-r)^7 + (r-1/2)*(29416216*(1-r)^6 +
        (r-1/2)*(86245397*(1-r)^5 + (r-1/2)*(145571245*(1-r)^4 + (r-1/2)*(142840438*(1-r)^3 +
        (r-1/2)*(79628110*(1-r)^2 + (r-1/2)*(23143344*(1-r)^1 + (r-1/2)*(2734048)))))))))/(78125) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : r ≤ 3/2
  · have hl : 0 ≤ r-1 := by linarith
    have hu : 0 ≤ 3/2-r := by linarith
    have hp : 0 ≤ (2734048*(3/2-r)^8 + (r-1)*(20601424*(3/2-r)^7 + (r-1)*(61834670*(3/2-r)^6 +
        (r-1)*(93509490*(3/2-r)^5 + (r-1)*(76850905*(3/2-r)^4 + (r-1)*(44346019*(3/2-r)^3 +
        (r-1)*(36251922*(3/2-r)^2 + (r-1)*(28057880*(3/2-r)^1 + (r-1)*(8845800)))))))))/(78125) := by positivity
    convert! hp using 1
    ring
  by_cases hit4 : r ≤ 2
  · have hl : 0 ≤ r-3/2 := by linarith
    have hu : 0 ≤ 2-r := by linarith
    have hp : 0 ≤ (8845800*(2-r)^8 + (r-3/2)*(113474920*(2-r)^7 + (r-3/2)*(634171202*(2-r)^6 +
        (r-3/2)*(1996733525*(2-r)^5 + (r-3/2)*(3859595635*(2-r)^4 + (r-3/2)*(4687025310*(2-r)^3 +
        (r-3/2)*(3494757450*(2-r)^2 + (r-3/2)*(1464708800*(2-r)^1 +
        (r-3/2)*(264575000)))))))))/(78125) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ r-2 := by linarith
  have hp : 0 ≤ ((r-2)*((r-2)*(2*(r-2)*((r-2)*(2*(r-2)*(2*(r-2)*(6*(r-2)*(1688*(r-2) + 35333) + 1868287) +
      17936915) + 101272835) + 169417295) + 324947925) + 162972800) + 33071875)/2500000 := by positivity
  convert! hp using 1
  ring


end EK.Slice
