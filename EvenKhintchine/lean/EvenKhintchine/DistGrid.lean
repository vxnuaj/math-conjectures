import EvenKhintchine.Grid
namespace EK.Cert
def dst (l h i : Nat) := max (3142000000 - (25*i*W/h))
  (25*(i+1)*W/l+1 - 3141000000)
def upper (i : Nat) := max (W*204800^32/(204800+i^2)^32+1)
  (((25*(i+1)*W/2449+1-1570000000)^3)/W^2+1)
def err (l h b i : Nat) := b*dst l h i ^ 2 / (20*W)+1 + upper i
def term (l h b i : Nat) := (W-err l h b i)^2*40^4/(W*(i+1)^4)
def total (l h b : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => total l h b n + term l h b (108+n)

set_option maxRecDepth 2048
set_option maxHeartbeats 0
theorem first_total : total 1303 1484 11 132 = 167133681 := by decide +kernel
theorem second_total : total 1483 1733 15 132 = 68104755 := by decide +kernel
theorem first : 11000000*4000 ≤ 268 * total 1303 1484 11 132 := by decide +kernel
theorem second : 4000000*4000 ≤ 268 * total 1483 1733 15 132 := by decide +kernel
end EK.Cert
