/- Both lower bounds use the conservation equations for the constant coefficients. -/
import Msverify.EstablishedBounds.OnePriceLoads
import Msverify.Counterexample.SevenBound

namespace Msverify.OnePrice
open Seven (leftStep midStep rightStep divide clash)

structure Rules (z : Arc → ℕ) : Prop where
  sinkH : z 0 = 18
  sinkA : z 1 = 14
  sinkB : z 2 = 18
  e0 : z 0 = z 4 + z 3
  e1 : z 1 = z 8 + z 7
  e2 : z 2 = z 11 + z 10
  e3 : z 3 = z 6 + z 5
  e4 : z 15 = z 4 + z 14
  e5 : z 9 = z 5 + z 8
  e6 : z 22 = z 6 + z 21
  e7 : z 12 = z 7 + z 11
  e8 : z 9 = z 17 + z 16
  e9 : z 18 = z 10 + z 17
  e10 : z 12 = z 14 + z 13
  e11 : z 15 = z 20 + z 19
  e12 : z 21 = z 18 + z 20

theorem extract (p : Routes) : Rules (y p) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply outer p 0; decide +kernel
  · apply outer p 1; decide +kernel
  · apply outer p 2; decide +kernel
  · apply join p 14; decide +kernel
  · apply join p 12; decide +kernel
  · apply join p 11; decide +kernel
  · apply join p 13; decide +kernel
  · apply join p 7; decide +kernel
  · apply join p 10; decide +kernel
  · apply join p 2; decide +kernel
  · apply join p 9; decide +kernel
  · apply join p 6; decide +kernel
  · apply join p 5; decide +kernel
  · apply join p 8; decide +kernel
  · apply join p 4; decide +kernel
  · apply join p 3; decide +kernel

set_option maxHeartbeats 2000000

theorem no_smaller {n : ℝ} (hn : 0 ≤ n) {p : Routes}
    (h : Below p n 13 3) : False := by
  let z := y p
  have r : Rules z := extract p
  have h0 : z 0 ∈ [18] := by simp [r.sinkH]
  have h1 : z 1 ∈ [14] := by simp [r.sinkA]
  have h2 : z 2 ∈ [18] := by simp [r.sinkB]
  have h3 : z 3 ∈ [14,18] := admit hn h 3 (by decide +kernel)
  have h4 : z 4 ∈ [0,14] := admit hn h 4 (by decide +kernel)
  have h5 : z 5 ∈ [0,14,18] := admit hn h 5 (by decide +kernel)
  have h6 : z 6 ∈ [0,14] := admit hn h 6 (by decide +kernel)
  have h7 : z 7 ∈ [0,14] := admit hn h 7 (by decide +kernel)
  have h8 : z 8 ∈ [0,14,18] := admit hn h 8 (by decide +kernel)
  have h9 : z 9 ∈ [14,18] := admit hn h 9 (by decide +kernel)
  have h10 : z 10 ∈ [0,14] := admit hn h 10 (by decide +kernel)
  have h11 : z 11 ∈ [14,18] := admit hn h 11 (by decide +kernel)
  have h12 : z 12 ∈ [14,18] := admit hn h 12 (by decide +kernel)
  have h13 : z 13 ∈ [0,14,18] := admit hn h 13 (by decide +kernel)
  have h14 : z 14 ∈ [14,18] := admit hn h 14 (by decide +kernel)
  have h15 : z 15 ∈ [14,18] := admit hn h 15 (by decide +kernel)
  have h16 : z 16 ∈ [0,14,18] := admit hn h 16 (by decide +kernel)
  have h17 : z 17 ∈ [14,18] := admit hn h 17 (by decide +kernel)
  have h18 : z 18 ∈ [14,18] := admit hn h 18 (by decide +kernel)
  have h19 : z 19 ∈ [0,14] := admit hn h 19 (by decide +kernel)
  have h20 : z 20 ∈ [14,18] := admit hn h 20 (by decide +kernel)
  have h21 : z 21 ∈ [32,36] := admit hn h 21 (by decide +kernel)
  have h22 : z 22 ∈ [32,36] := admit hn h 22 (by decide +kernel)
  have h4 : z 4 ∈ [0] := midStep r.e0 h0 h4 h3 (by decide +kernel)
  have h3 : z 3 ∈ [18] := rightStep r.e0 h0 h4 h3 (by decide +kernel)
  have h8 : z 8 ∈ [0,14] := midStep r.e1 h1 h8 h7 (by decide +kernel)
  have h11 : z 11 ∈ [18] := midStep r.e2 h2 h11 h10 (by decide +kernel)
  have h10 : z 10 ∈ [0] := rightStep r.e2 h2 h11 h10 (by decide +kernel)
  have h6 : z 6 ∈ [0] := midStep r.e3 h3 h6 h5 (by decide +kernel)
  have h5 : z 5 ∈ [18] := rightStep r.e3 h3 h6 h5 (by decide +kernel)
  have h9 : z 9 ∈ [18] := leftStep r.e5 h9 h5 h8 (by decide +kernel)
  have h8 : z 8 ∈ [0] := rightStep r.e5 h9 h5 h8 (by decide +kernel)
  have h12 : z 12 ∈ [18] := leftStep r.e7 h12 h7 h11 (by decide +kernel)
  have h7 : z 7 ∈ [0] := midStep r.e7 h12 h7 h11 (by decide +kernel)
  have h17 : z 17 ∈ [18] := midStep r.e8 h9 h17 h16 (by decide +kernel)
  have h16 : z 16 ∈ [0] := rightStep r.e8 h9 h17 h16 (by decide +kernel)
  have h18 : z 18 ∈ [18] := leftStep r.e9 h18 h10 h17 (by decide +kernel)
  have h14 : z 14 ∈ [18] := midStep r.e10 h12 h14 h13 (by decide +kernel)
  have h13 : z 13 ∈ [0] := rightStep r.e10 h12 h14 h13 (by decide +kernel)
  have h19 : z 19 ∈ [0] := rightStep r.e11 h15 h20 h19 (by decide +kernel)
  exact clash r.e1 h1 h8 h7 (by decide +kernel)

theorem drain {n : ℝ} (hn : 0 ≤ n) {p : Routes}
    (h : Below p n 19 4) : y p 19 = 0 := by
  let z := y p
  have r : Rules z := extract p
  have h0 : z 0 ∈ [18] := by simp [r.sinkH]
  have h1 : z 1 ∈ [14] := by simp [r.sinkA]
  have h2 : z 2 ∈ [18] := by simp [r.sinkB]
  have h3 : z 3 ∈ [0,14,18,32] := admit hn h 3 (by decide +kernel)
  have h4 : z 4 ∈ [0,14,18] := admit hn h 4 (by decide +kernel)
  have h5 : z 5 ∈ [0,14,18] := admit hn h 5 (by decide +kernel)
  have h6 : z 6 ∈ [0,14,18] := admit hn h 6 (by decide +kernel)
  have h7 : z 7 ∈ [0,14,18] := admit hn h 7 (by decide +kernel)
  have h8 : z 8 ∈ [0,14,18] := admit hn h 8 (by decide +kernel)
  have h9 : z 9 ∈ [14,18,32,36] := admit hn h 9 (by decide +kernel)
  have h10 : z 10 ∈ [0,14,18] := admit hn h 10 (by decide +kernel)
  have h11 : z 11 ∈ [0,14,18,32] := admit hn h 11 (by decide +kernel)
  have h12 : z 12 ∈ [14,18,32,36] := admit hn h 12 (by decide +kernel)
  have h13 : z 13 ∈ [0,14,18] := admit hn h 13 (by decide +kernel)
  have h14 : z 14 ∈ [0,14,18] := admit hn h 14 (by decide +kernel)
  have h15 : z 15 ∈ [0,14,18,32] := admit hn h 15 (by decide +kernel)
  have h16 : z 16 ∈ [0,14,18] := admit hn h 16 (by decide +kernel)
  have h17 : z 17 ∈ [0,14,18] := admit hn h 17 (by decide +kernel)
  have h18 : z 18 ∈ [0,14,18,32] := admit hn h 18 (by decide +kernel)
  by_contra h₀
  have full : z 19 ∈ [0,14,18] := admit hn h 19 (by decide +kernel)
  have h19 : z 19 ∈ [14,18] := (List.mem_cons.mp full).resolve_left h₀
  have h20 : z 20 ∈ [0,14,18,32] := admit hn h 20 (by decide +kernel)
  have h21 : z 21 ∈ [18,32,36,50] := admit hn h 21 (by decide +kernel)
  have h22 : z 22 ∈ [32,36,50] := admit hn h 22 (by decide +kernel)
  have h4 : z 4 ∈ [0,18] := midStep r.e0 h0 h4 h3 (by decide +kernel)
  have h3 : z 3 ∈ [0,18] := rightStep r.e0 h0 h4 h3 (by decide +kernel)
  have h8 : z 8 ∈ [0,14] := midStep r.e1 h1 h8 h7 (by decide +kernel)
  have h7 : z 7 ∈ [0,14] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
  have h11 : z 11 ∈ [0,18] := midStep r.e2 h2 h11 h10 (by decide +kernel)
  have h10 : z 10 ∈ [0,18] := rightStep r.e2 h2 h11 h10 (by decide +kernel)
  have h6 : z 6 ∈ [0,18] := midStep r.e3 h3 h6 h5 (by decide +kernel)
  have h5 : z 5 ∈ [0,18] := rightStep r.e3 h3 h6 h5 (by decide +kernel)
  have h9 : z 9 ∈ [14,18,32] := leftStep r.e5 h9 h5 h8 (by decide +kernel)
  have h12 : z 12 ∈ [14,18,32] := leftStep r.e7 h12 h7 h11 (by decide +kernel)
  have h15 : z 15 ∈ [14,18,32] := leftStep r.e11 h15 h20 h19 (by decide +kernel)
  have h20 : z 20 ∈ [0,14,18] := midStep r.e11 h15 h20 h19 (by decide +kernel)
  rcases divide h3 with h3|h3
  · have h4 : z 4 ∈ [18] := midStep r.e0 h0 h4 h3 (by decide +kernel)
    have h6 : z 6 ∈ [0] := midStep r.e3 h3 h6 h5 (by decide +kernel)
    have h5 : z 5 ∈ [0] := rightStep r.e3 h3 h6 h5 (by decide +kernel)
    have h15 : z 15 ∈ [18,32] := leftStep r.e4 h15 h4 h14 (by decide +kernel)
    have h14 : z 14 ∈ [0,14] := rightStep r.e4 h15 h4 h14 (by decide +kernel)
    have h9 : z 9 ∈ [14] := leftStep r.e5 h9 h5 h8 (by decide +kernel)
    have h8 : z 8 ∈ [14] := rightStep r.e5 h9 h5 h8 (by decide +kernel)
    have h21 : z 21 ∈ [32,36,50] := rightStep r.e6 h22 h6 h21 (by decide +kernel)
    have h17 : z 17 ∈ [0,14] := midStep r.e8 h9 h17 h16 (by decide +kernel)
    have h16 : z 16 ∈ [0,14] := rightStep r.e8 h9 h17 h16 (by decide +kernel)
    have h18 : z 18 ∈ [14,18,32] := midStep r.e12 h21 h18 h20 (by decide +kernel)
    have h7 : z 7 ∈ [0] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
    have h12 : z 12 ∈ [18] := leftStep r.e7 h12 h7 h11 (by decide +kernel)
    have h11 : z 11 ∈ [18] := rightStep r.e7 h12 h7 h11 (by decide +kernel)
    have h14 : z 14 ∈ [0] := midStep r.e10 h12 h14 h13 (by decide +kernel)
    have h13 : z 13 ∈ [18] := rightStep r.e10 h12 h14 h13 (by decide +kernel)
    have h10 : z 10 ∈ [0] := rightStep r.e2 h2 h11 h10 (by decide +kernel)
    have h15 : z 15 ∈ [18] := leftStep r.e4 h15 h4 h14 (by decide +kernel)
    have h18 : z 18 ∈ [14] := leftStep r.e9 h18 h10 h17 (by decide +kernel)
    have h17 : z 17 ∈ [14] := rightStep r.e9 h18 h10 h17 (by decide +kernel)
    have h20 : z 20 ∈ [0] := midStep r.e11 h15 h20 h19 (by decide +kernel)
    have h19 : z 19 ∈ [18] := rightStep r.e11 h15 h20 h19 (by decide +kernel)
    exact clash r.e12 h21 h18 h20 (by decide +kernel)
  · have h4 : z 4 ∈ [0] := midStep r.e0 h0 h4 h3 (by decide +kernel)
    have h15 : z 15 ∈ [14,18] := leftStep r.e4 h15 h4 h14 (by decide +kernel)
    have h14 : z 14 ∈ [14,18] := rightStep r.e4 h15 h4 h14 (by decide +kernel)
    have h20 : z 20 ∈ [0] := midStep r.e11 h15 h20 h19 (by decide +kernel)
    have h21 : z 21 ∈ [18,32] := leftStep r.e12 h21 h18 h20 (by decide +kernel)
    have h18 : z 18 ∈ [18,32] := midStep r.e12 h21 h18 h20 (by decide +kernel)
    rcases divide h5 with h5|h5
    · have h6 : z 6 ∈ [18] := midStep r.e3 h3 h6 h5 (by decide +kernel)
      have h9 : z 9 ∈ [14] := leftStep r.e5 h9 h5 h8 (by decide +kernel)
      have h8 : z 8 ∈ [14] := rightStep r.e5 h9 h5 h8 (by decide +kernel)
      have h22 : z 22 ∈ [36,50] := leftStep r.e6 h22 h6 h21 (by decide +kernel)
      have h17 : z 17 ∈ [0,14] := midStep r.e8 h9 h17 h16 (by decide +kernel)
      have h16 : z 16 ∈ [0,14] := rightStep r.e8 h9 h17 h16 (by decide +kernel)
      have h10 : z 10 ∈ [18] := midStep r.e9 h18 h10 h17 (by decide +kernel)
      have h7 : z 7 ∈ [0] := rightStep r.e1 h1 h8 h7 (by decide +kernel)
      have h11 : z 11 ∈ [0] := midStep r.e2 h2 h11 h10 (by decide +kernel)
      exact clash r.e7 h12 h7 h11 (by decide +kernel)
    · have h6 : z 6 ∈ [0] := midStep r.e3 h3 h6 h5 (by decide +kernel)
      have h9 : z 9 ∈ [18,32] := leftStep r.e5 h9 h5 h8 (by decide +kernel)
      have h22 : z 22 ∈ [32] := leftStep r.e6 h22 h6 h21 (by decide +kernel)
      have h21 : z 21 ∈ [32] := rightStep r.e6 h22 h6 h21 (by decide +kernel)
      have h18 : z 18 ∈ [32] := midStep r.e12 h21 h18 h20 (by decide +kernel)
      have h10 : z 10 ∈ [18] := midStep r.e9 h18 h10 h17 (by decide +kernel)
      have h17 : z 17 ∈ [14] := rightStep r.e9 h18 h10 h17 (by decide +kernel)
      have h11 : z 11 ∈ [0] := midStep r.e2 h2 h11 h10 (by decide +kernel)
      have h12 : z 12 ∈ [14] := leftStep r.e7 h12 h7 h11 (by decide +kernel)
      have h7 : z 7 ∈ [14] := midStep r.e7 h12 h7 h11 (by decide +kernel)
      have h9 : z 9 ∈ [32] := leftStep r.e8 h9 h17 h16 (by decide +kernel)
      have h16 : z 16 ∈ [18] := rightStep r.e8 h9 h17 h16 (by decide +kernel)
      have h14 : z 14 ∈ [14] := midStep r.e10 h12 h14 h13 (by decide +kernel)
      have h13 : z 13 ∈ [0] := rightStep r.e10 h12 h14 h13 (by decide +kernel)
      have h8 : z 8 ∈ [0] := midStep r.e1 h1 h8 h7 (by decide +kernel)
      have h15 : z 15 ∈ [14] := leftStep r.e4 h15 h4 h14 (by decide +kernel)
      exact clash r.e5 h9 h5 h8 (by decide +kernel)

end Msverify.OnePrice
