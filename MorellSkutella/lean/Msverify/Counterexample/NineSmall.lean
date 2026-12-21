/- The additional two-private-sink part in the nine-destination graph. -/
import Msverify.Counterexample.NineLarge

namespace Msverify.Nine

open Node Case Letter Link Pair Spur Joint Elbow

set_option maxHeartbeats 1000000 in
theorem little_excluded (p : Routes nine) (h : Below p) (i : Fin (extra nine)) :
    load p (spur i f0) ≠ high nine := by
  let y (e) := load p (spur i e)
  intro h0
  change y f0 = 47 at h0
  have hn (e) : 0 ≤ y e := nonnegative p _
  have hq (e) : y e = 0 ∨ 35 ≤ y e := quantum p _
  have hp (e) : y e = 0 ∨ (35 ≤ y e ∧ y e ≤ 47) ∨ 70 ≤ y e := by
    have hw := possible p (spur i e)
    change y e = 0 ∨ (35 ≤ y e ∧ y e ≤ 47) ∨ 2*35 ≤ y e at hw
    norm_num at hw
    exact hw
  have hb (a b : Spur) {s : ℝ} (hs : y a + y b = s) (hl : s ≤ 47) :
      y a = 0 ∨ y a = s := binary p hs hl
  have hj (j) : incidence (load p) (little i j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have hA : y f1 = 47 := neg_injective (sink_load p (minor i U))
  have hB : y f2 = 36 := neg_injective (sink_load p (minor i V))
  have hm6 : y f0 + y f11 = y f12 := sub_eq_zero.mp (hj tm6)
  have ha5 : y f1 = y f7 + y f8 := sub_eq_zero.mp (hj ta5)
  have ha3 : y f2 = y f3 + y f4 := sub_eq_zero.mp (hj ta3)
  have ha4 : y f3 = y f5 + y f6 := sub_eq_zero.mp (hj ta4)
  have hm5 : y f4 + y f8 = y f9 := sub_eq_zero.mp (hj tm5)
  have hm7 : y f5 + y f14 = y f15 := sub_eq_zero.mp (hj tm7)
  have hm8 : y f6 + y f15 = y f16 := sub_eq_zero.mp (hj tm8)
  have hm10 : y f7 + y f17 = y f19 := sub_eq_zero.mp (hj tm10)
  have ha6 : y f9 = y f10 + y f11 := sub_eq_zero.mp (hj ta6)
  have hm11 : y f10 + y f18 = y f20 := sub_eq_zero.mp (hj tm11)
  have ha7 : y f12 = y f13 + y f14 := sub_eq_zero.mp (hj ta7)
  have hm12 : y f13 + y f20 = y f21 := sub_eq_zero.mp (hj tm12)
  have ha9 : y f16 = y f17 + y f18 := sub_eq_zero.mp (hj ta9)
  have l9 : -(47+1) < y f9 - 48 := (abs_lt.mp (h (spur i f9))).1
  have l16 : -(47+1) < y f16 - 48 := (abs_lt.mp (h (spur i f16))).1
  have u12 : y f12 - 35 < 47+1 := (abs_lt.mp (h (spur i f12))).2
  have u17 : y f17 - 35 < 47+1 := (abs_lt.mp (h (spur i f17))).2
  have u19 : y f19 - 46 < 47+1 := (abs_lt.mp (h (spur i f19))).2
  have u20 : y f20 - 35 < 47+1 := (abs_lt.mp (h (spur i f20))).2
  have u21 : y f21 - 46 < 47+1 := (abs_lt.mp (h (spur i f21))).2
  have c4 := hb f4 f3 (s:=36) (by linarith only [ha3,hB]) (by norm_num)
  have c8 := hb f8 f7 (s:=47) (by linarith only [ha5,hA]) le_rfl
  have z11 := (hq f11).resolve_right (by
    intro a
    have tiny : y f11 < 36 := by linarith only [u12,hm6,h0]
    rcases c4 with he|he <;> rcases c8 with hf|hf <;>
      rcases hp f10 with m|m|m <;> linarith only [tiny,he,hf,hm5,ha6,m,a])
  have f12 : y f12 = 47 := by linarith only [hm6,h0,z11]
  have h10 : y f10 = y f4 + y f8 := by linarith only [hm5,ha6,z11]
  have h16 : y f16 = y f3 + y f14 := by linarith only [hm7,hm8,ha4]
  have c14 := hb f14 f13 (s:=47) (by linarith only [ha7,f12]) le_rfl
  rcases c4 with z|f
  · have b := c8.resolve_left (by intro he; linarith only [hm5,l9,z,he])
    have t : y f10 = 47 := by linarith only [h10,z,b]
    have f3 : y f3 = 36 := by linarith only [z,ha3,hB]
    have z14 := c14.resolve_right (by
      intro g
      have u : y f16 = 83 := by linarith only [g,f3,h16]
      rcases hp f17 with k|k|k <;> rcases hp f18 with w|w|w <;>
        linarith only [k,w,u,ha9,u17,u20,t,hm11])
    linarith only [z14,ha7,f12,hm12,u21,hm11,t,hn f18]
  · have z := c8.resolve_right (by
      intro he; linarith only [h10,f,he,hm11,u20,hn f18])
    have f7 : y f7 = 47 := by linarith only [z,ha5,hA]
    have t : y f10 = 36 := by linarith only [h10,f,z]
    have z3 : y f3 = 0 := by linarith only [f,ha3,hB]
    have g := c14.resolve_left (by intro he; linarith only [h16,he,z3,l16])
    have split := hb f17 f18 (s:=47) (by linarith only [g,z3,h16,ha9]) le_rfl
    rcases split with z'|f'
    · linarith only [g,z3,h16,ha9,z',u20,hm11,t]
    · linarith only [u19,f',f7,hm10]

end Msverify.Nine
