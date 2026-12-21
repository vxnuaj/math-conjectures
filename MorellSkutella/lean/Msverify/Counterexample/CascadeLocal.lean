/- The shared first stage forces the placement at the four exposed arcs. -/
import Msverify.Counterexample.CascadeLoads

namespace Msverify.Cascade

open Nine (Link)
open Nine.Link

variable (p : Routes)

def Stage (y : Link → ℝ) (s : ℝ) : Prop :=
  y e0 = 66 ∧
  y e1 = 66 ∧
  y e2 = 66 ∧
  y e3 = s ∧
  y e0 + y e8 = y e9 ∧
  y e1 = y e6 + y e7 ∧
  y e2 = y e10 + y e11 ∧
  y e3 = y e4 + y e5 ∧
  y e4 + y e13 = y e14 ∧
  y e5 + y e7 = y e8 ∧
  y e6 + y e16 = y e17 ∧
  y e9 + y e15 = y e18 ∧
  y e10 = y e12 + y e13 ∧
  y e11 + y e22 = y e23 ∧
  y e14 = y e15 + y e16 ∧
  y e18 = y e21 + y e22 ∧
  0 < y e8 ∧
  y e9 < 2*66 + s ∧
  0 < y e14 ∧
  y e16 < 66 + s ∧
  y e17 < 2*66 ∧
  y e18 < 2*66 + s ∧
  y e21 < 2*66 ∧
  y e22 < 2*66 ∧
  y e23 < 2*66

def Finish (y : Link → ℝ) (s : ℝ) : Prop :=
  y e12 + y e33 = y e34 ∧
  y e17 = y e19 + y e20 ∧
  y e19 + y e25 = y e26 ∧
  y e20 + y e28 = y e29 ∧
  y e21 = y e27 + y e28 ∧
  y e23 = y e24 + y e25 ∧
  y e24 + y e34 = y e35 ∧
  y e26 + y e31 = y e32 ∧
  y e27 + y e32 = y e33 ∧
  y e29 = y e30 + y e31 ∧
  y e26 < 66 + s ∧
  y e29 < 66 + s ∧
  0 < y e32 ∧
  s < y e33 ∧
  y e34 < 3*66 ∧
  y e35 < 3*66 + s

set_option maxHeartbeats 1400000 in
theorem forced (f : Link → Arc) {s : ℝ} (hs : s ≤ 54)
    (h : Stage (fun e => load p (f e)) s) :
    load p (f e12) = 66 ∧ load p (f e17) = s ∧
    load p (f e21) = 66 ∧ load p (f e23) = 66 := by
  let y (e) := load p (f e)
  have hn (e) : 0 ≤ y e := nonnegative p _
  have hb (a b : Link) {s : ℝ} (hs : y a + y b = s) (hl : s ≤ 66) :
      y a = 0 ∨ y a = s := binary p hs hl
  change Stage y s at h
  obtain ⟨h0,hA,hB,hC,hm6,ha5,ha7,ha4,hm8,hm5,hm9,hm10,ha8,hm12,ha9,ha12,l8,u9,l14,u16,u17,u18,u21,u22,u23⟩ := h
  have hp : s ≤ (66 : ℝ) := by linarith
  have c5 := hb e5 e4 (s:=s) (by linarith only [ha4,hC]) hp
  have c7 := hb e7 e6 (s:=66) (by linarith only [ha5,hA]) le_rfl
  have c10 := hb e10 e11 (s:=66) (by linarith only [ha7,hB]) le_rfl
  have z5 := c5.resolve_right (by
    intro b
    have z7 := c7.resolve_right (by intro a; linarith only [hm5,hm6,a,b,h0,u9])
    have f6 : y e6 = 66 := by linarith only [z7,ha5,hA]
    have z4 : y e4 = 0 := by linarith only [ha4,hC,b]
    have f10 := c10.resolve_left (by
      intro z; linarith only [z,z4,ha8,hm8,l14,hn e12])
    have f13 := (hb e13 e12 (s:=66) (by linarith only [ha8,f10]) le_rfl).resolve_left
      (by intro z; linarith only [z,z4,hm8,l14])
    have f14 : y e14 = 66 := by linarith only [f13,z4,hm8]
    have z15 := (hb e15 e16 (s:=66) (by linarith only [ha9,f14]) le_rfl).resolve_right
      (by intro a; linarith only [a,hm10,u18,hm6,hm5,h0,b,z7])
    linarith only [z15,f6,ha9,f14,hm9,u17])
  have f7 := c7.resolve_left (by intro z; linarith only [z5,z,hm5,l8])
  have f4 : y e4 = s := by linarith only [z5,ha4,hC]
  have z6 : y e6 = 0 := by linarith only [f7,ha5,hA]
  have f9 : y e9 = 2*66 := by linarith only [hm6,h0,f7,z5,hm5]
  have z15 : y e15 = 0 := by
    have tiny : y e15 < s := by linarith only [hm10,u18,f9]
    rcases c10 with hz|hf
    · have z : y e13 = 0 := le_antisymm (by linarith only [hz,ha8,hn e12]) (hn _)
      exact (hb e15 e16 (s:=s) (by linarith only [z,ha9,f4,hm8]) hp).resolve_right
        (ne_of_lt tiny)
    rcases hb e13 e12 (s:=66) (by linarith only [ha8,hf]) le_rfl with z|z
    · exact (hb e15 e16 (s:=s) (by linarith only [z,ha9,f4,hm8]) hp).resolve_right
        (ne_of_lt tiny)
    exact gap (possible p (f e15)) (possible p (f e16)) hs
      (by change y e15 + y e16 = 66+s; linarith only [z,ha9,f4,hm8]) tiny
  have f18 : y e18 = 2*66 := by linarith only [z15,f9,hm10]
  have z13 : y e13 = 0 := by
    rcases c10 with hz|hf
    · exact le_antisymm (by linarith only [hz,ha8,hn e12]) (hn _)
    exact (hb e13 e12 (s:=66) (by linarith only [hf,ha8]) le_rfl).resolve_right
      (by intro a; linarith only [a,hm8,ha9,z15,f4,u16])
  have f17 : y e17 = s := by linarith only [z13,hm8,ha9,z15,f4,z6,hm9]
  have f21 : y e21 = 66 := by
    have ht : y e21 + y e22 = 2*66 := by linarith only [f18,ha12]
    rcases double p (a:=f e21) (b:=f e22) ht with z|z|z
    · change y e21 = 0 at z
      linarith only [ht,z,u22]
    · exact z
    · exact (ne_of_lt u21 z).elim
  have f22 : y e22 = 66 := by linarith only [f21,f18,ha12]
  have z11 := (hb e11 e10 (s:=66) (by linarith only [ha7,hB]) le_rfl).resolve_right
    (by intro b; linarith only [b,f22,hm12,u23])
  have f12 : y e12 = 66 := by linarith only [ha8,z13,ha7,hB,z11]
  have f23 : y e23 = 66 := by linarith only [f22,z11,hm12]
  exact ⟨f12,f17,f21,f23⟩

set_option maxHeartbeats 1000000 in
theorem impossible (f : Link → Arc) {s : ℝ} (hs : s ≤ 54)
    (h : Stage (fun e => load p (f e)) s)
    (g : Finish (fun e => load p (f e)) s) : False := by
  let y (e) := load p (f e)
  have hn (e) : 0 ≤ y e := nonnegative p _
  have hb (a b : Link) {s : ℝ} (hs : y a + y b = s) (hl : s ≤ 66) :
      y a = 0 ∨ y a = s := binary p hs hl
  change Finish y s at g
  obtain ⟨hm17,ha11,hm13,hm14,ha14,ha13,hm18,hm15,hm16,ha15,u26,u29,l32,l33,u34,u35⟩ := g
  have hf : y e12 = 66 ∧ y e17 = s ∧ y e21 = 66 ∧ y e23 = 66 := forced p f hs h
  obtain ⟨f12,f17,f21,f23⟩ := hf
  have hp : s ≤ (66 : ℝ) := by linarith
  have c19 := hb e19 e20 (s:=s) (by linarith only [f17,ha11]) hp
  have c25 := hb e25 e24 (s:=66) (by linarith only [f23,ha13]) le_rfl
  have c28 := hb e28 e27 (s:=66) (by linarith only [f21,ha14]) le_rfl
  have tot : y e30 + y e35 = 3*66 + s := by
    linarith only [hm18,hm17,hm16,hm15,hm14,hm13,ha15,ha14,ha13,ha11,f12,f21,f23,f17]
  have l30 : 0 < y e30 := by linarith only [u35,tot]
  rcases c19 with z|f
  · have f20 : y e20 = s := by linarith only [z,f17,ha11]
    have z28 := c28.resolve_right (by intro g; linarith only [g,f20,hm14,u29])
    have f30 := (hb e30 e31 (s:=s) (by linarith only [f20,z28,hm14,ha15])
      hp).resolve_left (ne_of_gt l30)
    have z31 : y e31 = 0 := by linarith only [f30,f20,z28,ha15,hm14]
    have f25 := c25.resolve_left (by intro a; linarith only [z,z31,a,hm13,hm15,l32])
    linarith only [f25,f23,ha13,hm18,u34,tot,f30]
  · have z20 : y e20 = 0 := by linarith only [f,f17,ha11]
    have z25 := c25.resolve_right (by intro a; linarith only [a,f,hm13,u26])
    have f28 := c28.resolve_left (by
      intro a; linarith only [a,z20,hm14,ha15,l30,hn e31])
    have f30 := (hb e30 e31 (s:=66) (by linarith only [f28,z20,hm14,ha15])
      le_rfl).resolve_left (ne_of_gt l30)
    linarith only [f21,f28,ha14,hm16,hm15,z25,f,hm13,hm14,z20,ha15,f30,l33]

end Msverify.Cascade
