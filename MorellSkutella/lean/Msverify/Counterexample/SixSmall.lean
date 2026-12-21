/- Finite-domain elimination on the small section. -/
import Msverify.Counterexample.SixLoads
import Msverify.Counterexample.SevenBound

namespace Msverify.Six.Small
open Seven (leftStep midStep rightStep divide clash)

structure Rules (z : Arc → ℕ) : Prop where
  inRange : ∀ i, z i ∈ allowed ∧ z i ≤ ref i + 539 ∧ ref i ≤ z i + 539
  pin0 : z 227 = 539
  pin1 : z 228 = 539
  pin2 : z 229 = 405
  e0 : z 239 = z 227 + z 238
  e1 : z 228 = z 235 + z 234
  e2 : z 229 = z 231 + z 230
  e3 : z 230 = z 233 + z 232
  e4 : z 236 = z 231 + z 235
  e5 : z 242 = z 232 + z 241
  e6 : z 243 = z 233 + z 242
  e7 : z 246 = z 234 + z 244
  e8 : z 236 = z 238 + z 237
  e9 : z 247 = z 237 + z 245
  e10 : z 239 = z 241 + z 240
  e11 : z 248 = z 240 + z 247
  e12 : z 243 = z 245 + z 244

theorem admit {x a : ℕ} {T : List ℕ}
    (h : a ∈ allowed ∧ a ≤ x + 539 ∧ x ≤ a + 539)
    (w : ∀ i ∈ allowed, i ≤ x + 539 → x ≤ i + 539 → i ∈ T) : a ∈ T :=
  w a h.1 h.2.1 h.2.2

set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

theorem contradiction (z : Arc → ℕ) (r : Rules z) : False := by
  have h0 : z 227 ∈ [539] := by simp [r.pin0]
  have h1 : z 228 ∈ [539] := by simp [r.pin1]
  have h2 : z 229 ∈ [405] := by simp [r.pin2]
  have h3 : z 230 ∈ [0,405,478,539] := admit (r.inRange 230) (by decide +kernel)
  have h4 : z 231 ∈ [0,405,478,539] := admit (r.inRange 231) (by decide +kernel)
  have h5 : z 232 ∈ [0,405,478,539] := admit (r.inRange 232) (by decide +kernel)
  have h6 : z 233 ∈ [0,405,478,539] := admit (r.inRange 233) (by decide +kernel)
  have h7 : z 234 ∈ [0,405,478,539] := admit (r.inRange 234) (by decide +kernel)
  have h8 : z 235 ∈ [0,405,478,539,883,944] := admit (r.inRange 235) (by decide +kernel)
  have h9 : z 236 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 236) (by decide +kernel)
  have h10 : z 237 ∈ [0,405,478,539] := admit (r.inRange 237) (by decide +kernel)
  have h11 : z 238 ∈ [0,405,478,539] := admit (r.inRange 238) (by decide +kernel)
  have h12 : z 239 ∈ [0,405,478,539,883] := admit (r.inRange 239) (by decide +kernel)
  have h13 : z 240 ∈ [0,405,478,539] := admit (r.inRange 240) (by decide +kernel)
  have h14 : z 241 ∈ [0,405,478,539] := admit (r.inRange 241) (by decide +kernel)
  have h15 : z 242 ∈ [0,405,478,539,883,944,1017,1078] := admit (r.inRange 242) (by decide +kernel)
  have h16 : z 243 ∈ [405,478,539,883,944,1017,1078] := admit (r.inRange 243) (by decide +kernel)
  have h17 : z 244 ∈ [0,405,478,539,883] := admit (r.inRange 244) (by decide +kernel)
  have h18 : z 245 ∈ [0,405,478,539] := admit (r.inRange 245) (by decide +kernel)
  have h19 : z 246 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 246) (by decide +kernel)
  have h20 : z 247 ∈ [0,405,478,539,883] := admit (r.inRange 247) (by decide +kernel)
  have h21 : z 248 ∈ [0,405,478,539,883,944,1017] := admit (r.inRange 248) (by decide +kernel)
  have h12 : z 239 ∈ [539] := leftStep r.e0 h12 h0 h11 (by decide +kernel)
  have h11 : z 238 ∈ [0] := rightStep r.e0 h12 h0 h11 (by decide +kernel)
  have h8 : z 235 ∈ [0,539] := midStep r.e1 h1 h8 h7 (by decide +kernel)
  have h7 : z 234 ∈ [0,539] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
  have h4 : z 231 ∈ [0,405] := midStep r.e2 h2 h4 h3 (by decide +kernel)
  have h3 : z 230 ∈ [0,405] := rightStep r.e2 h2 h4 h3 (by decide +kernel)
  have h6 : z 233 ∈ [0,405] := midStep r.e3 h3 h6 h5 (by decide +kernel)
  have h5 : z 232 ∈ [0,405] := rightStep r.e3 h3 h6 h5 (by decide +kernel)
  have h9 : z 236 ∈ [405,539,944] := leftStep r.e4 h9 h4 h8 (by decide +kernel)
  have h15 : z 242 ∈ [0,405,478,539,883,944] := leftStep r.e5 h15 h5 h14 (by decide +kernel)
  have h16 : z 243 ∈ [405,478,539,883,944] := leftStep r.e6 h16 h6 h15 (by decide +kernel)
  have h9 : z 236 ∈ [405,539] := leftStep r.e8 h9 h11 h10 (by decide +kernel)
  have h10 : z 237 ∈ [405,539] := rightStep r.e8 h9 h11 h10 (by decide +kernel)
  have h20 : z 247 ∈ [405,539,883] := leftStep r.e9 h20 h10 h18 (by decide +kernel)
  have h18 : z 245 ∈ [0,478] := rightStep r.e9 h20 h10 h18 (by decide +kernel)
  have h14 : z 241 ∈ [0,539] := midStep r.e10 h12 h14 h13 (by decide +kernel)
  have h13 : z 240 ∈ [0,539] := rightStep r.e10 h12 h14 h13 (by decide +kernel)
  have h21 : z 248 ∈ [405,539,883,944] := leftStep r.e11 h21 h13 h20 (by decide +kernel)
  have h16 : z 243 ∈ [405,478,539,883] := leftStep r.e12 h16 h18 h17 (by decide +kernel)
  have h15 : z 242 ∈ [0,405,539,944] := leftStep r.e5 h15 h5 h14 (by decide +kernel)
  have h16 : z 243 ∈ [405,539] := leftStep r.e6 h16 h6 h15 (by decide +kernel)
  have h15 : z 242 ∈ [0,405,539] := rightStep r.e6 h16 h6 h15 (by decide +kernel)
  have h18 : z 245 ∈ [0] := midStep r.e12 h16 h18 h17 (by decide +kernel)
  have h17 : z 244 ∈ [405,539] := rightStep r.e12 h16 h18 h17 (by decide +kernel)
  have h19 : z 246 ∈ [405,539,944] := leftStep r.e7 h19 h7 h17 (by decide +kernel)
  have h20 : z 247 ∈ [405,539] := leftStep r.e9 h20 h10 h18 (by decide +kernel)
  have h21 : z 248 ∈ [405,539,944] := leftStep r.e11 h21 h13 h20 (by decide +kernel)
  rcases divide h3 with h3|h3
  · have h4 : z 231 ∈ [405] := midStep r.e2 h2 h4 h3 (by decide +kernel)
    have h6 : z 233 ∈ [0] := midStep r.e3 h3 h6 h5 (by decide +kernel)
    have h5 : z 232 ∈ [0] := rightStep r.e3 h3 h6 h5 (by decide +kernel)
    have h9 : z 236 ∈ [405] := leftStep r.e4 h9 h4 h8 (by decide +kernel)
    have h8 : z 235 ∈ [0] := rightStep r.e4 h9 h4 h8 (by decide +kernel)
    have h15 : z 242 ∈ [0,539] := leftStep r.e5 h15 h5 h14 (by decide +kernel)
    have h16 : z 243 ∈ [539] := leftStep r.e6 h16 h6 h15 (by decide +kernel)
    have h15 : z 242 ∈ [539] := rightStep r.e6 h16 h6 h15 (by decide +kernel)
    have h10 : z 237 ∈ [405] := rightStep r.e8 h9 h11 h10 (by decide +kernel)
    have h20 : z 247 ∈ [405] := leftStep r.e9 h20 h10 h18 (by decide +kernel)
    have h21 : z 248 ∈ [405,944] := leftStep r.e11 h21 h13 h20 (by decide +kernel)
    have h17 : z 244 ∈ [539] := rightStep r.e12 h16 h18 h17 (by decide +kernel)
    have h7 : z 234 ∈ [539] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
    have h14 : z 241 ∈ [539] := rightStep r.e5 h15 h5 h14 (by decide +kernel)
    exact clash r.e7 h19 h7 h17 (by decide +kernel)
  · have h4 : z 231 ∈ [0] := midStep r.e2 h2 h4 h3 (by decide +kernel)
    have h9 : z 236 ∈ [539] := leftStep r.e4 h9 h4 h8 (by decide +kernel)
    have h8 : z 235 ∈ [539] := rightStep r.e4 h9 h4 h8 (by decide +kernel)
    have h10 : z 237 ∈ [539] := rightStep r.e8 h9 h11 h10 (by decide +kernel)
    have h20 : z 247 ∈ [539] := leftStep r.e9 h20 h10 h18 (by decide +kernel)
    have h21 : z 248 ∈ [539] := leftStep r.e11 h21 h13 h20 (by decide +kernel)
    have h13 : z 240 ∈ [0] := midStep r.e11 h21 h13 h20 (by decide +kernel)
    have h7 : z 234 ∈ [0] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
    have h19 : z 246 ∈ [405,539] := leftStep r.e7 h19 h7 h17 (by decide +kernel)
    have h14 : z 241 ∈ [539] := midStep r.e10 h12 h14 h13 (by decide +kernel)
    have h15 : z 242 ∈ [539] := leftStep r.e5 h15 h5 h14 (by decide +kernel)
    have h5 : z 232 ∈ [0] := midStep r.e5 h15 h5 h14 (by decide +kernel)
    have h16 : z 243 ∈ [539] := leftStep r.e6 h16 h6 h15 (by decide +kernel)
    have h6 : z 233 ∈ [0] := midStep r.e6 h16 h6 h15 (by decide +kernel)
    have h17 : z 244 ∈ [539] := rightStep r.e12 h16 h18 h17 (by decide +kernel)
    exact clash r.e3 h3 h6 h5 (by decide +kernel)

theorem extract (p : Routes) (h : Below p) (hc : y p 227 = 539) :
    Rules (y p) := by
  refine ⟨screen p h,hc,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply outer p 4; decide +kernel
  · apply outer p 5; decide +kernel
  · apply join p 157; decide +kernel
  · apply join p 160; decide +kernel
  · apply join p 161; decide +kernel
  · apply join p 155; decide +kernel
  · apply join p 159; decide +kernel
  · apply join p 154; decide +kernel
  · apply join p 153; decide +kernel
  · apply join p 149; decide +kernel
  · apply join p 158; decide +kernel
  · apply join p 151; decide +kernel
  · apply join p 156; decide +kernel
  · apply join p 150; decide +kernel
  · apply join p 152; decide +kernel

end Msverify.Six.Small
