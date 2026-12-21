import EvenKhintchine.SliceOuter

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

def top (q r : ℝ) := (1+q*(r-1))*denom q r-3*q*(1-q)*(r-1)^2

def cap (q : ℝ) := (3-q)*((1+(1-q)/3)/2)-5*farCoeff q*((3-q)+3/2)/27

variable {q : ℝ}

theorem three_unit (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ denom q (1/3)-(1+q)*top q (1/3) := by
  unfold top denom
  have hl : 0 ≤ q-0 := by linarith
  have hu : 0 ≤ 1-q := by linarith
  have hp : 0 ≤ ((q-0)*(1*(1-q)^2 + (q-0)*(10*(1-q)^1 + (q-0)*(7))))/(9/2) := by positivity
  convert! hp using 1
  ring

theorem three_line (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ denom q (1/3)-(7/8+8/5*q)*top q (1/3) := by
  unfold top denom
  by_cases hit1 : q ≤ 1/4
  · have hl : 0 ≤ q-0 := by linarith
    have hu : 0 ≤ 1/4-q := by linarith
    have hp : 0 ≤ (600*(1/4-q)^3 + (q-0)*(1060*(1/4-q)^2 + (q-0)*(605*(1/4-q)^1 + (q-0)*(129))))/(45/2) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : q ≤ 1/2
  · have hl : 0 ≤ q-1/4 := by linarith
    have hu : 0 ≤ 1/2-q := by linarith
    have hp : 0 ≤ (129*(1/2-q)^3 + (q-1/4)*(169*(1/2-q)^2 + (q-1/4)*(188*(1/2-q)^1 + (q-1/4)*(132))))/(45/2) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ q-1/2 := by linarith
  have hu : 0 ≤ 1-q := by linarith
  have hp : 0 ≤ (33*(1-q)^3 + (q-1/2)*(203*(1-q)^2 + (q-1/2)*(496*(1-q)^1 + (q-1/2)*(294))))/(45) := by positivity
  convert! hp using 1
  ring

theorem five_line (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ denom q (1/2)*denom q (2/5)-(7/8+12/5*q)*top q (1/2)*top q (2/5) := by
  unfold top denom
  by_cases hit1 : q ≤ 1/4
  · have hl : 0 ≤ q-0 := by linarith
    have hu : 0 ≤ 1/4-q := by linarith
    have hp : 0 ≤ (614400*(1/4-q)^5 + (q-0)*(1919360*(1/4-q)^4 + (q-0)*(2189072*(1/4-q)^3 +
        (q-0)*(1124728*(1/4-q)^2 + (q-0)*(291223*(1/4-q)^1 + (q-0)*(50535))))))/(1000/3) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : q ≤ 1/2
  · have hl : 0 ≤ q-1/4 := by linarith
    have hu : 0 ≤ 1/2-q := by linarith
    have hp : 0 ≤ (50535*(1/2-q)^5 + (q-1/4)*(214127*(1/2-q)^4 + (q-1/4)*(816344*(1/2-q)^3 +
        (q-1/4)*(1612744*(1/2-q)^2 + (q-1/4)*(1383472*(1/2-q)^1 + (q-1/4)*(423408))))))/(1000/3) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ q-1/2 := by linarith
  have hu : 0 ≤ 1-q := by linarith
  have hp : 0 ≤ (26463*(1-q)^5 + (q-1/2)*(224011*(1-q)^4 + (q-1/2)*(709648*(1-q)^3 +
      (q-1/2)*(1027076*(1-q)^2 + (q-1/2)*(691760*(1-q)^1 + (q-1/2)*(176640))))))/(2000/3) := by positivity
  convert! hp using 1
  ring

theorem buffer_lower (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ cap q*denom q (1/3)-rate q*3*top q (1/3)*(3-q) := by
  unfold top denom cap farCoeff rate
  by_cases hit1 : q ≤ 1/2
  · have hl : 0 ≤ q-0 := by linarith
    have hu : 0 ≤ 1/2-q := by linarith
    have hp : 0 ≤ (49320*(1/2-q)^4 + (q-0)*(109510*(1/2-q)^3 + (q-0)*(84244*(1/2-q)^2 +
        (q-0)*(26196*(1/2-q)^1 + (q-0)*(2925)))))/(2025) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : q ≤ 3/4
  · have hl : 0 ≤ q-1/2 := by linarith
    have hu : 0 ≤ 3/4-q := by linarith
    have hp : 0 ≤ (46800*(3/4-q)^4 + (q-1/2)*(71232*(3/4-q)^3 + (q-1/2)*(25720*(3/4-q)^2 +
        (q-1/2)*(9124*(3/4-q)^1 + (q-1/2)*(8619)))))/(2025) := by positivity
    convert! hp using 1
    ring
  have hl : 0 ≤ q-3/4 := by linarith
  have hu : 0 ≤ 1-q := by linarith
  have hp : 0 ≤ (8619*(1-q)^4 + (q-3/4)*(59828*(1-q)^3 + (q-3/4)*(177832*(1-q)^2 + (q-3/4)*(197968*(1-q)^1
      + (q-3/4)*(72128)))))/(2025) := by positivity
  convert! hp using 1
  ring

theorem buffer_upper (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ initialFee q/4*3*denom q 3*(3-q)-cap q*top q 3 := by
  unfold top denom cap farCoeff initialFee
  have hl : 0 ≤ q-0 := by linarith
  have hu : 0 ≤ 1-q := by linarith
  have hp : 0 ≤ (2142*(1-q)^4 + (q-0)*(14257*(1-q)^3 + (q-0)*(21163*(1-q)^2 + (q-0)*(11125*(1-q)^1 +
      (q-0)*(1785)))))/(540) := by positivity
  convert! hp using 1
  ring


end EK.Slice
