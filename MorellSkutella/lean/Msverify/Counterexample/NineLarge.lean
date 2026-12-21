/- Neither large part can route the shared demand below the claimed radius. -/
import Msverify.Counterexample.NineLoads

namespace Msverify.Nine

open Node Case Letter Link Joint

variable {r : Case} (p : Routes r)

set_option maxHeartbeats 2500000 in
theorem large_excluded (h : Below p) (i : Fin (count r)) :
    load p (link i e0) ≠ high r := by
  let y (e) := load p (link i e)
  intro h0
  change y e0 = high r at h0
  have hp := params r
  have hn (e) : 0 ≤ y e := nonnegative p _
  have hq (e) : y e = 0 ∨ low r ≤ y e := quantum p _
  have hb (a b : Link) {s : ℝ} (hs : y a + y b = s) (hl : s ≤ high r) :
      y a = 0 ∨ y a = s := binary p hs hl
  have hj (j) : incidence (load p) (large i j) = 0 := by
    rw [law]
    simp [multiflowBalance,realEndpointBalance]
  have hA : y e1 = high r := neg_injective (sink_load p (major i A))
  have hB : y e2 = high r := neg_injective (sink_load p (major i B))
  have hC : y e3 = low r := neg_injective (sink_load p (major i C))
  have hm6 : y e0 + y e8 = y e9 := sub_eq_zero.mp (hj m6)
  have ha5 : y e1 = y e6 + y e7 := sub_eq_zero.mp (hj a5)
  have ha7 : y e2 = y e10 + y e11 := sub_eq_zero.mp (hj a7)
  have ha4 : y e3 = y e4 + y e5 := sub_eq_zero.mp (hj a4)
  have hm8 : y e4 + y e13 = y e14 := sub_eq_zero.mp (hj m8)
  have hm5 : y e5 + y e7 = y e8 := sub_eq_zero.mp (hj m5)
  have hm9 : y e6 + y e16 = y e17 := sub_eq_zero.mp (hj m9)
  have hm10 : y e9 + y e15 = y e18 := sub_eq_zero.mp (hj m10)
  have ha8 : y e10 = y e12 + y e13 := sub_eq_zero.mp (hj a8)
  have hm12 : y e11 + y e22 = y e23 := sub_eq_zero.mp (hj m12)
  have hm17 : y e12 + y e33 = y e34 := sub_eq_zero.mp (hj m17)
  have ha9 : y e14 = y e15 + y e16 := sub_eq_zero.mp (hj a9)
  have ha11 : y e17 = y e19 + y e20 := sub_eq_zero.mp (hj a11)
  have ha12 : y e18 = y e21 + y e22 := sub_eq_zero.mp (hj a12)
  have hm13 : y e19 + y e25 = y e26 := sub_eq_zero.mp (hj m13)
  have hm14 : y e20 + y e28 = y e29 := sub_eq_zero.mp (hj m14)
  have ha14 : y e21 = y e27 + y e28 := sub_eq_zero.mp (hj a14)
  have ha13 : y e23 = y e24 + y e25 := sub_eq_zero.mp (hj a13)
  have hm18 : y e24 + y e34 = y e35 := sub_eq_zero.mp (hj m18)
  have hm15 : y e26 + y e31 = y e32 := sub_eq_zero.mp (hj m15)
  have hm16 : y e27 + y e32 = y e33 := sub_eq_zero.mp (hj m16)
  have ha15 : y e29 = y e30 + y e31 := sub_eq_zero.mp (hj a15)
  have upper (e : Link) : y e < longMass r e + (high r + 1) :=
    sub_lt_iff_lt_add'.mp (abs_lt.mp (h (link i e))).2
  have lower (e : Link) : longMass r e - (high r + 1) < y e := by
    have he : -(high r + 1) < y e - longMass r e := (abs_lt.mp (h (link i e))).1
    linarith only [he]
  have l8 : 0 < y e8 := (show 0 ≤ longMass r e8 - (high r + 1) by
    cases r <;> norm_num [low,high,longMass]).trans_lt (lower _)
  have u9 : y e9 < 2*high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have l14 : 0 < y e14 := (show 0 ≤ longMass r e14 - (high r + 1) by
    cases r <;> norm_num [low,high,longMass]).trans_lt (lower _)
  have u16 : y e16 < high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u17 : y e17 < 2*high r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u18 : y e18 < 2*high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u21 : y e21 < 2*high r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u22 : y e22 < 2*high r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u23 : y e23 < 2*high r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u26 : y e26 < high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u29 : y e29 < high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have l32 : 0 < y e32 := (show 0 ≤ longMass r e32 - (high r + 1) by
    cases r <;> norm_num [low,high,longMass]).trans_lt (lower _)
  have l33 : low r < y e33 := (show low r ≤ longMass r e33 - (high r + 1) by
    cases r <;> norm_num [low,high,longMass]).trans_lt (lower _)
  have u34 : y e34 < 3*high r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have u35 : y e35 < 3*high r + low r := (upper _).trans_le (by
    cases r <;> norm_num [low,high,longMass])
  have c5 := hb e5 e4 (s:=low r) (by linarith only [ha4,hC]) hp.2.1
  have c7 := hb e7 e6 (s:=high r) (by linarith only [ha5,hA]) le_rfl
  have c10 := hb e10 e11 (s:=high r) (by linarith only [ha7,hB]) le_rfl
  have z5 := c5.resolve_right (by
    intro b
    have z7 := c7.resolve_right (by intro a; linarith only [hm5,hm6,a,b,h0,u9])
    have f6 : y e6 = high r := by linarith only [z7,ha5,hA]
    have z4 : y e4 = 0 := by linarith only [ha4,hC,b]
    have f10 := c10.resolve_left (by
      intro z; linarith only [z,z4,ha8,hm8,l14,hn e12])
    have f13 := (hb e13 e12 (s:=high r) (by linarith only [ha8,f10]) le_rfl).resolve_left
      (by intro z; linarith only [z,z4,hm8,l14])
    have f14 : y e14 = high r := by linarith only [f13,z4,hm8]
    have z15 := (hb e15 e16 (s:=high r) (by linarith only [ha9,f14]) le_rfl).resolve_right
      (by intro a; linarith only [a,hm10,u18,hm6,hm5,h0,b,z7])
    linarith only [z15,f6,ha9,f14,hm9,u17])
  have f7 := c7.resolve_left (by intro z; linarith only [z5,z,hm5,l8])
  have f4 : y e4 = low r := by linarith only [z5,ha4,hC]
  have z6 : y e6 = 0 := by linarith only [f7,ha5,hA]
  have f9 : y e9 = 2*high r := by linarith only [hm6,h0,f7,z5,hm5]
  have z15 := (hq e15).resolve_right (by intro a; linarith only [a,hm10,u18,f9])
  have f18 : y e18 = 2*high r := by linarith only [z15,f9,hm10]
  have z13 : y e13 = 0 := by
    rcases c10 with hz|hf
    · exact le_antisymm (by linarith only [hz,ha8,hn e12]) (hn _)
    exact (hb e13 e12 (s:=high r) (by linarith only [hf,ha8]) le_rfl).resolve_right
      (by intro a; linarith only [a,hm8,ha9,z15,f4,u16])
  have f17 : y e17 = low r := by linarith only [z13,hm8,ha9,z15,f4,z6,hm9]
  have f21 : y e21 = high r := by
    have ht : y e21 + y e22 = 2*high r := by linarith only [f18,ha12]
    rcases double p (a:=link i e21) (b:=link i e22) ht with z|z|z
    · change y e21 = 0 at z
      linarith only [ht,z,u22]
    · exact z
    · exact (ne_of_lt u21 z).elim
  have f22 : y e22 = high r := by linarith only [f21,f18,ha12]
  have z11 := (hb e11 e10 (s:=high r) (by linarith only [ha7,hB]) le_rfl).resolve_right
    (by intro b; linarith only [b,f22,hm12,u23])
  have f12 : y e12 = high r := by linarith only [ha8,z13,ha7,hB,z11]
  have f23 : y e23 = high r := by linarith only [f22,z11,hm12]
  have c19 := hb e19 e20 (s:=low r) (by linarith only [f17,ha11]) hp.2.1
  have c25 := hb e25 e24 (s:=high r) (by linarith only [f23,ha13]) le_rfl
  have c28 := hb e28 e27 (s:=high r) (by linarith only [f21,ha14]) le_rfl
  have tot : y e30 + y e35 = 3*high r + low r := by
    linarith only [hm18,hm17,hm16,hm15,hm14,hm13,ha15,ha14,ha13,ha11,f12,f21,f23,f17]
  have l30 : 0 < y e30 := by linarith only [u35,tot]
  rcases c19 with z|f
  · have f20 : y e20 = low r := by linarith only [z,f17,ha11]
    have z28 := c28.resolve_right (by intro g; linarith only [g,f20,hm14,u29])
    have f30 := (hb e30 e31 (s:=low r) (by linarith only [f20,z28,hm14,ha15])
      hp.2.1).resolve_left (ne_of_gt l30)
    have z31 : y e31 = 0 := by linarith only [f30,f20,z28,ha15,hm14]
    have f25 := c25.resolve_left (by intro a; linarith only [z,z31,a,hm13,hm15,l32])
    linarith only [f25,f23,ha13,hm18,u34,tot,f30]
  · have z20 : y e20 = 0 := by linarith only [f,f17,ha11]
    have z25 := c25.resolve_right (by intro a; linarith only [a,f,hm13,u26])
    have f28 := c28.resolve_left (by
      intro a; linarith only [a,z20,hm14,ha15,l30,hn e31])
    have f30 := (hb e30 e31 (s:=high r) (by linarith only [f28,z20,hm14,ha15])
      le_rfl).resolve_left (ne_of_gt l30)
    linarith only [f21,f28,ha14,hm16,hm15,z25,f,hm13,hm14,z20,ha15,f30,l33]

end Msverify.Nine
