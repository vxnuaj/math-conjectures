import EvenKhintchine.SlicePoly

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2800000
set_option maxRecDepth 4096

theorem longB_nonneg (y : ℝ) : 0 ≤ longB y := by
  unfold longB
  by_cases hStart : y ≤ (-4)
  · have hz : 0 ≤ (-4)-y := by linarith
    have hp : 0 ≤ (((-4)-y)*(((-4)-y)*(((-4)-y)*(((-4)-y)*(3*((-4)-y)*(844*((-4)-y) + 20371) + 543460) +
        2201875) + 4285130) + 3778568) + 1284072)/5000000 := by positivity
    convert! hp using 1
    ring
  by_cases hit1 : y ≤ (-3)
  · have hl : 0 ≤ y-(-4) := by linarith
    have hu : 0 ≤ (-3)-y := by linarith
    have hp : 0 ≤ (1284072*((-3)-y)^6 + (y-(-4))*(3925864*((-3)-y)^5 + (y-(-4))*(4653370*((-3)-y)^4 +
        (y-(-4))*(2834405*((-3)-y)^3 + (y-(-4))*(1124015*((-3)-y)^2 + (y-(-4))*(372294*((-3)-y)^1
        + (y-(-4))*(73638)))))))/(5000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-2)
  · have hl : 0 ≤ y-(-3) := by linarith
    have hu : 0 ≤ (-2)-y := by linarith
    have hp : 0 ≤ (73638*((-2)-y)^6 + (y-(-3))*(511362*((-2)-y)^5 + (y-(-3))*(1819355*((-2)-y)^4 +
        (y-(-3))*(3048035*((-2)-y)^3 + (y-(-3))*(2512900*((-2)-y)^2 + (y-(-3))*(998212*((-2)-y)^1
        + (y-(-3))*(154248)))))))/(5000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ (-1)
  · have hl : 0 ≤ y-(-2) := by linarith
    have hu : 0 ≤ (-1)-y := by linarith
    have hp : 0 ≤ (154248*((-1)-y)^6 + (y-(-2))*(852764*((-1)-y)^5 + (y-(-2))*(1785660*((-1)-y)^4 +
        (y-(-2))*(1806365*((-1)-y)^3 + (y-(-2))*(1003305*((-1)-y)^2 + (y-(-2))*(361094*((-1)-y)^1
        + (y-(-2))*(79542)))))))/(5000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit4 : y ≤ 0
  · have hl : 0 ≤ y-(-1) := by linarith
    have hu : 0 ≤ 0-y := by linarith
    have hp : 0 ≤ (79542*(0-y)^6 + (y-(-1))*(593410*(0-y)^5 + (y-(-1))*(2164885*(0-y)^4 +
        (y-(-1))*(4503035*(0-y)^3 + (y-(-1))*(5229350*(0-y)^2 + (y-(-1))*(3103800*(0-y)^1 +
        (y-(-1))*(729000)))))))/(5000000) := by positivity
    convert! hp using 1
    ring
  by_cases hit5 : y ≤ 4
  · have hl : 0 ≤ y-0 := by linarith
    have hu : 0 ≤ 4-y := by linarith
    have hp : 0 ≤ (91125*(4-y)^6 + (y-0)*(1181850*(4-y)^5 + (y-0)*(5833075*(4-y)^4 + (y-0)*(12987220*(4-y)^3
        + (y-0)*(12138995*(4-y)^2 + (y-0)*(3241970*(4-y)^1 + (y-0)*(644229)))))))/(2560000000) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ y-4 := by linarith
  have hp : 0 ≤ ((y-4)*((y-4)*((y-4)*((y-4)*(3*(y-4)*(844*(y-4) + 20141) + 529660) + 2004205) + 2796290) +
      1246808) + 5153832)/5000000 := by positivity
  convert! hp using 1
  ring

theorem shortB_nonneg (y : ℝ) : 0 ≤ shortB y := by
  unfold shortB
  by_cases hStart : y ≤ (-3)
  · have hz : 0 ≤ (-3)-y := by linarith
    have hp : 0 ≤ (((-3)-y)*(207*((-3)-y) + 146) + 80)/5000 := by positivity
    convert! hp using 1
    ring
  by_cases hit1 : y ≤ (-9/4)
  · have hl : 0 ≤ y-(-3) := by linarith
    have hu : 0 ≤ (-9/4)-y := by linarith
    have hp : 0 ≤ (1280*((-9/4)-y)^2 + (y-(-3))*(808*((-9/4)-y)^1 + (y-(-3))*(1391)))/(45000) := by positivity
    convert! hp using 1
    ring
  by_cases hit2 : y ≤ (-3/2)
  · have hl : 0 ≤ y-(-9/4) := by linarith
    have hu : 0 ≤ (-3/2)-y := by linarith
    have hp : 0 ≤ (1391*((-3/2)-y)^2 + (y-(-9/4))*(4756*((-3/2)-y)^1 + (y-(-9/4))*(5228)))/(45000) := by positivity
    convert! hp using 1
    ring
  by_cases hit3 : y ≤ 0
  · have hl : 0 ≤ y-(-3/2) := by linarith
    have hu : 0 ≤ 0-y := by linarith
    have hp : 0 ≤ (1307*(0-y)^2 + (y-(-3/2))*(5464*(0-y)^1 + (y-(-3/2))*(6020)))/(45000) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ y-0 := by linarith
  have hp : 0 ≤ ((y-0)*(207*(y-0) + 1096) + 1505)/5000 := by positivity
  convert! hp using 1
  ring

theorem longA_pos (y : ℝ) (hy : 0 ≤ y) : 0 ≤ longA y+1 := by
  unfold longA
  by_cases hit1 : y ≤ 4
  · have hl : 0 ≤ y-0 := by linarith
    have hu : 0 ≤ 4-y := by linarith
    have hp : 0 ≤ (15125*(4-y)^6 + (y-0)*(279520*(4-y)^5 + (y-0)*(2080325*(4-y)^4 + (y-0)*(6035264*(4-y)^3 +
        (y-0)*(6533703*(4-y)^2 + (y-0)*(1613056*(4-y)^1 + (y-0)*(312703)))))))/(512000000) := by positivity
    convert! hp using 1
    ring
  have hz : 0 ≤ y-4 := by linarith
  have hp : 0 ≤ ((y-4)*((y-4)*((y-4)*((y-4)*((y-4)*(3961*(y-4) + 89392) + 733546) + 2555762) + 3158968) +
      1052648) + 5003248)/2000000 := by positivity
  convert! hp using 1
  ring

theorem shortA_pos (y : ℝ) (hy : 0 ≤ y) : 0 ≤ shortA y+1 := by
  unfold shortA
  have hz : 0 ≤ y-0 := by linarith
  have hp : 0 ≤ ((y-0)*(1208*(y-0) + 4683) + 6930)/10000 := by positivity
  convert! hp using 1
  ring

theorem longA_left (y : ℝ) (hy : y ≤ (-4)) : 0 ≤ longA y := by
  unfold longA
  have hz : 0 ≤ (-4)-y := by linarith
  have hp : 0 ≤ (((-4)-y)*(((-4)-y)*(((-4)-y)*(((-4)-y)*(((-4)-y)*(3961*((-4)-y) + 100736) + 960426) +
      4267470) + 9179144) + 9102872) + 1965616)/2000000 := by positivity
  convert! hp using 1
  ring

theorem shortA_left (y : ℝ) (hy : y ≤ (-9/2)) : 0 ≤ shortA y := by
  unfold shortA
  have hz : 0 ≤ (-9/2)-y := by linarith
  have hp : 0 ≤ (2*((-9/2)-y)*(1208*((-9/2)-y) + 6189) + 637)/20000 := by positivity
  convert! hp using 1
  ring


end EK.Slice
