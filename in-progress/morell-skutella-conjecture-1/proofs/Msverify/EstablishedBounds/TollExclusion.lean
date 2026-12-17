/- Three binary splits suffice to exclude the distinguished light exit. -/
import Msverify.EstablishedBounds.TollDomain

namespace Msverify.Toll
open Finset

theorem join {z : Wire → ℤ} (h : conserved z) (q : Place) {e a b : Wire}
    (p : q.val < 47 ∧ q ≠ 0 ∧ a ≠ b ∧
      (atNode q = ({e},{a,b}) ∨ atNode q = ({a,b},{e}))) :
    z e = z a + z b := by
  obtain ⟨h₁,h₂,h₃,p⟩ := p
  have t := h q h₁
  rw [net,if_neg h₂,sub_eq_zero] at t
  rcases p with eq|eq
  · rw [eq] at t
    simpa only [sum_singleton,sum_pair h₃] using t
  rw [eq] at t
  simpa only [sum_singleton,sum_pair h₃] using t.symm

structure Rules (z : Wire → ℤ) : Prop where
  e0 : z 0 = z 3 + z 4
  e1 : z 1 = z 5 + z 6
  e2 : z 5 = z 7 + z 8
  e3 : z 9 = z 3 + z 7
  e4 : z 9 = z 10 + z 11
  e5 : z 12 = z 6 + z 10
  e6 : z 12 = z 13 + z 14
  e7 : z 15 = z 8 + z 13
  e8 : z 15 = z 16 + z 17
  e9 : z 18 = z 11 + z 16
  e10 : z 18 = z 19 + z 20
  e11 : z 21 = z 4 + z 17
  e12 : z 22 = z 14 + (z 19 + z 21)
  e13 : (z 19 + z 21) = z 19 + z 21
  e14 : z 22 = z 23 + z 24
  e15 : z 23 = z 25 + z 26
  e16 : z 25 = z 27 + z 28
  e17 : z 29 = z 2 + z 27
  e18 : z 29 = z 30 + z 31
  e19 : z 32 = z 24 + z 30
  e20 : z 32 = z 33 + z 34
  e21 : z 33 = z 35 + z 36
  e22 : z 35 = z 37 + z 38
  e23 : z 39 = z 20 + z 36
  e24 : z 40 = z 37 + z 39
  e25 : z 40 = z 41 + z 42
  e26 : z 43 = z 28 + z 41
  e27 : z 43 = z 44 + z 45
  e28 : z 46 = z 34 + z 42
  e29 : (z 38 + z 46) = z 38 + z 46
  e30 : (z 38 + z 46) = z 47 + z 48
  e31 : z 47 = z 49 + z 50
  e32 : z 51 = z 44 + z 49
  e33 : z 51 = z 52 + z 53
  e34 : z 54 = z 48 + z 52
  e35 : z 54 = z 55 + z 56
  e36 : z 57 = z 45 + z 55
  e37 : z 57 = z 58 + z 59
  e38 : z 58 = z 60 + z 61
  e39 : z 60 = z 62 + z 63
  e40 : z 64 = z 50 + z 61
  e41 : z 65 = z 62 + z 64
  e42 : z 65 = z 66 + z 67
  e43 : z 68 = z 53 + z 66
  e44 : z 68 = z 69 + z 70
  e45 : z 71 = z 63 + z 69
  e46 : z 72 = z 59 + z 67
  e47 : z 73 = z 71 + z 72

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem extract {z : Wire → ℤ} (h : conserved z) : Rules z := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply join h 1; decide +kernel
  · apply join h 2; decide +kernel
  · apply join h 3; decide +kernel
  · apply join h 4; decide +kernel
  · apply join h 5; decide +kernel
  · apply join h 6; decide +kernel
  · apply join h 7; decide +kernel
  · apply join h 8; decide +kernel
  · apply join h 9; decide +kernel
  · apply join h 10; decide +kernel
  · apply join h 11; decide +kernel
  · apply join h 12; decide +kernel
  · have eq := h 13 (by decide)
    rw [net,show atNode 13 = ({22},{14,19,21}) by decide,if_neg (by decide : (13:Place) ≠ 0)] at eq
    simp +decide at eq
    linarith
  · rfl
  · apply join h 14; decide +kernel
  · apply join h 15; decide +kernel
  · apply join h 16; decide +kernel
  · apply join h 17; decide +kernel
  · apply join h 18; decide +kernel
  · apply join h 19; decide +kernel
  · apply join h 20; decide +kernel
  · apply join h 21; decide +kernel
  · apply join h 22; decide +kernel
  · apply join h 23; decide +kernel
  · apply join h 24; decide +kernel
  · apply join h 25; decide +kernel
  · apply join h 26; decide +kernel
  · apply join h 27; decide +kernel
  · apply join h 28; decide +kernel
  · rfl
  · have eq := h 29 (by decide)
    rw [net,show atNode 29 = ({47,48},{38,46}) by decide,if_neg (by decide : (29:Place) ≠ 0)] at eq
    simp +decide at eq
    linarith
  · apply join h 30; decide +kernel
  · apply join h 31; decide +kernel
  · apply join h 32; decide +kernel
  · apply join h 33; decide +kernel
  · apply join h 34; decide +kernel
  · apply join h 35; decide +kernel
  · apply join h 36; decide +kernel
  · apply join h 37; decide +kernel
  · apply join h 38; decide +kernel
  · apply join h 39; decide +kernel
  · apply join h 40; decide +kernel
  · apply join h 41; decide +kernel
  · apply join h 42; decide +kernel
  · apply join h 43; decide +kernel
  · apply join h 44; decide +kernel
  · apply join h 45; decide +kernel
  · apply join h 46; decide +kernel

variable {a b c : ℤ} {A B C T : List ℤ}

theorem leftStep (eq : a = b + c) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (w : ∀ u ∈ A, ∀ v ∈ B, ∀ r ∈ C, u = v + r → u ∈ T) : a ∈ T :=
  w a ha b hb c hc eq

theorem midStep (eq : a = b + c) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (w : ∀ u ∈ A, ∀ v ∈ B, ∀ r ∈ C, u = v + r → v ∈ T) : b ∈ T :=
  w a ha b hb c hc eq

theorem rightStep (eq : a = b + c) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (w : ∀ u ∈ A, ∀ v ∈ B, ∀ r ∈ C, u = v + r → r ∈ T) : c ∈ T :=
  w a ha b hb c hc eq

theorem clash (eq : a = b + c) (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C)
    (w : ∀ u ∈ A, ∀ v ∈ B, ∀ r ∈ C, u = v + r → False) : False :=
  w a ha b hb c hc eq

theorem divide (h : a ∈ [b,c]) : a ∈ [b] ∨ a ∈ [c] := by simpa using h

theorem exclusion {f : Fin 3 → Wire → ℤ} {k j : ℕ} (hb : bit f)
    (h : within (k+j) (x k j) f) (s : Starts f) : f 2 70 = 0 := by
  by_contra bad
  obtain ⟨eq70,eq73,eq26,eq31,eq56⟩ := exits_if hb h s ((hb 2 70).resolve_left bad)
  let z := amount 0 f
  have r := extract (internal s)
  have h0 : z 0 ∈ [0,38,49,87] := range_on hb h 0 (by decide +kernel)
  have h1 : z 1 ∈ [0,38,49,87] := range_on hb h 1 (by decide +kernel)
  have h2 : z 2 ∈ [0,38,49,87] := range_on hb h 2 (by decide +kernel)
  have h3 : z 3 ∈ [0,38,49] := range_on hb h 3 (by decide +kernel)
  have h4 : z 4 ∈ [0,38,49] := range_on hb h 4 (by decide +kernel)
  have h5 : z 5 ∈ [0,38,49] := range_on hb h 5 (by decide +kernel)
  have h6 : z 6 ∈ [0,38,49] := range_on hb h 6 (by decide +kernel)
  have h7 : z 7 ∈ [0,38,49] := range_on hb h 7 (by decide +kernel)
  have h8 : z 8 ∈ [0,38,49] := range_on hb h 8 (by decide +kernel)
  have h9 : z 9 ∈ [38,49,87,98] := range_on hb h 9 (by decide +kernel)
  have h10 : z 10 ∈ [0,38,49] := range_on hb h 10 (by decide +kernel)
  have h11 : z 11 ∈ [0,38,49] := range_on hb h 11 (by decide +kernel)
  have h12 : z 12 ∈ [0,38,49] := range_on hb h 12 (by decide +kernel)
  have h13 : z 13 ∈ [0,38,49] := range_on hb h 13 (by decide +kernel)
  have h14 : z 14 ∈ [0,38,49] := range_on hb h 14 (by decide +kernel)
  have h15 : z 15 ∈ [38,49,87,98] := range_on hb h 15 (by decide +kernel)
  have h16 : z 16 ∈ [0,38,49] := range_on hb h 16 (by decide +kernel)
  have h17 : z 17 ∈ [0,38,49] := range_on hb h 17 (by decide +kernel)
  have h18 : z 18 ∈ [0,38,49] := range_on hb h 18 (by decide +kernel)
  have h19 : z 19 ∈ [0,38,49] := range_on hb h 19 (by decide +kernel)
  have h20 : z 20 ∈ [0,38,49] := range_on hb h 20 (by decide +kernel)
  have h21 : z 21 ∈ [0,38,49,87] := range_on hb h 21 (by decide +kernel)
  have h22 : z 22 ∈ [49,87,98,136] := range_on hb h 22 (by decide +kernel)
  have h23 : z 23 ∈ [38,49,87,98] := range_on hb h 23 (by decide +kernel)
  have h24 : z 24 ∈ [0,38,49,87] := range_on hb h 24 (by decide +kernel)
  have h25 : z 25 ∈ [0,38,49] := range_on hb h 25 (by decide +kernel)
  have h26 : z 26 ∈ [0] := by simp [z,eq26]
  have h27 : z 27 ∈ [0,38,49] := range_on hb h 27 (by decide +kernel)
  have h28 : z 28 ∈ [0,38,49] := range_on hb h 28 (by decide +kernel)
  have h29 : z 29 ∈ [38,49,87,98] := range_on hb h 29 (by decide +kernel)
  have h30 : z 30 ∈ [0,38,49] := range_on hb h 30 (by decide +kernel)
  have h31 : z 31 ∈ [0] := by simp [z,eq31]
  have h32 : z 32 ∈ [38,49,87,98] := range_on hb h 32 (by decide +kernel)
  have h33 : z 33 ∈ [0,38,49,87] := range_on hb h 33 (by decide +kernel)
  have h34 : z 34 ∈ [0,38,49] := range_on hb h 34 (by decide +kernel)
  have h35 : z 35 ∈ [0,38,49] := range_on hb h 35 (by decide +kernel)
  have h36 : z 36 ∈ [0,38,49] := range_on hb h 36 (by decide +kernel)
  have h37 : z 37 ∈ [0,38,49] := range_on hb h 37 (by decide +kernel)
  have h38 : z 38 ∈ [0,38,49] := range_on hb h 38 (by decide +kernel)
  have h39 : z 39 ∈ [0,38,49] := range_on hb h 39 (by decide +kernel)
  have h40 : z 40 ∈ [38,49,87,98] := range_on hb h 40 (by decide +kernel)
  have h41 : z 41 ∈ [0,38,49] := range_on hb h 41 (by decide +kernel)
  have h42 : z 42 ∈ [0,38,49] := range_on hb h 42 (by decide +kernel)
  have h43 : z 43 ∈ [0,38,49,87] := range_on hb h 43 (by decide +kernel)
  have h44 : z 44 ∈ [0,38,49] := range_on hb h 44 (by decide +kernel)
  have h45 : z 45 ∈ [0,38,49] := range_on hb h 45 (by decide +kernel)
  have h46 : z 46 ∈ [0,38,49,87] := range_on hb h 46 (by decide +kernel)
  have h47 : z 47 ∈ [0,38,49] := range_on hb h 47 (by decide +kernel)
  have h48 : z 48 ∈ [0,38,49] := range_on hb h 48 (by decide +kernel)
  have h49 : z 49 ∈ [0,38,49] := range_on hb h 49 (by decide +kernel)
  have h50 : z 50 ∈ [0,38,49] := range_on hb h 50 (by decide +kernel)
  have h51 : z 51 ∈ [38,49,87,98] := range_on hb h 51 (by decide +kernel)
  have h52 : z 52 ∈ [0,38,49] := range_on hb h 52 (by decide +kernel)
  have h53 : z 53 ∈ [0,38,49] := range_on hb h 53 (by decide +kernel)
  have h54 : z 54 ∈ [38,49,87,98] := range_on hb h 54 (by decide +kernel)
  have h55 : z 55 ∈ [0,38,49,87] := range_on hb h 55 (by decide +kernel)
  have h56 : z 56 ∈ [0] := by simp [z,eq56]
  have h57 : z 57 ∈ [38,49,87,98] := range_on hb h 57 (by decide +kernel)
  have h58 : z 58 ∈ [0,38,49,87] := range_on hb h 58 (by decide +kernel)
  have h59 : z 59 ∈ [0,38,49] := range_on hb h 59 (by decide +kernel)
  have h60 : z 60 ∈ [0,38,49] := range_on hb h 60 (by decide +kernel)
  have h61 : z 61 ∈ [0,38,49] := range_on hb h 61 (by decide +kernel)
  have h62 : z 62 ∈ [0,38,49] := range_on hb h 62 (by decide +kernel)
  have h63 : z 63 ∈ [0,38,49] := range_on hb h 63 (by decide +kernel)
  have h64 : z 64 ∈ [0,38,49] := range_on hb h 64 (by decide +kernel)
  have h65 : z 65 ∈ [38,49,87,98] := range_on hb h 65 (by decide +kernel)
  have h66 : z 66 ∈ [0,38,49] := range_on hb h 66 (by decide +kernel)
  have h67 : z 67 ∈ [0,38,49,87] := range_on hb h 67 (by decide +kernel)
  have h68 : z 68 ∈ [0,38,49] := range_on hb h 68 (by decide +kernel)
  have h69 : z 69 ∈ [0,38,49] := range_on hb h 69 (by decide +kernel)
  have h70 : z 70 ∈ [38] := by simp [z,eq70]
  have h71 : z 71 ∈ [38,49,87,98] := range_on hb h 71 (by decide +kernel)
  have h72 : z 72 ∈ [0,38,49,87,98] := range_on hb h 72 (by decide +kernel)
  have h73 : z 73 ∈ [98] := by simp [z,eq73]
  have h74 : (z 19 + z 21) ∈ [0,38,49,76,87,98,125,136,147,174] := small_sum hb h 19 21 (by decide +kernel) (by decide +kernel)
  have h75 : (z 38 + z 46) ∈ [0,38,49,76,87,98,125,136,147,174] := small_sum hb h 38 46 (by decide +kernel) (by decide +kernel)
  have h74 : (z 19 + z 21) ∈ [0,38,49,87,98,136] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
  have h23 : z 23 ∈ [38,49] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
  have h25 : z 25 ∈ [38,49] := midStep r.e15 h23 h25 h26 (by decide +kernel)
  have h29 : z 29 ∈ [38,49] := leftStep r.e18 h29 h30 h31 (by decide +kernel)
  have h30 : z 30 ∈ [38,49] := midStep r.e18 h29 h30 h31 (by decide +kernel)
  have h24 : z 24 ∈ [0,38,49] := midStep r.e19 h32 h24 h30 (by decide +kernel)
  have h75 : (z 38 + z 46) ∈ [0,38,49,76,87,98,125,136] := leftStep r.e29 h75 h38 h46 (by decide +kernel)
  have h75 : (z 38 + z 46) ∈ [0,38,49,76,87,98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
  have h54 : z 54 ∈ [38,49,87] := leftStep r.e35 h54 h55 h56 (by decide +kernel)
  have h55 : z 55 ∈ [38,49,87] := midStep r.e35 h54 h55 h56 (by decide +kernel)
  have h68 : z 68 ∈ [38] := leftStep r.e44 h68 h69 h70 (by decide +kernel)
  have h69 : z 69 ∈ [0] := midStep r.e44 h68 h69 h70 (by decide +kernel)
  have h71 : z 71 ∈ [38,49] := leftStep r.e45 h71 h63 h69 (by decide +kernel)
  have h63 : z 63 ∈ [38,49] := midStep r.e45 h71 h63 h69 (by decide +kernel)
  have h71 : z 71 ∈ [49] := midStep r.e47 h73 h71 h72 (by decide +kernel)
  have h72 : z 72 ∈ [49] := rightStep r.e47 h73 h71 h72 (by decide +kernel)
  have h22 : z 22 ∈ [49,87,98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
  have h2 : z 2 ∈ [0,38,49] := midStep r.e17 h29 h2 h27 (by decide +kernel)
  have h60 : z 60 ∈ [38,49] := leftStep r.e39 h60 h62 h63 (by decide +kernel)
  have h62 : z 62 ∈ [0] := midStep r.e39 h60 h62 h63 (by decide +kernel)
  have h65 : z 65 ∈ [38,49] := leftStep r.e41 h65 h62 h64 (by decide +kernel)
  have h64 : z 64 ∈ [38,49] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
  have h67 : z 67 ∈ [0,38,49] := rightStep r.e42 h65 h66 h67 (by decide +kernel)
  have h53 : z 53 ∈ [0,38] := midStep r.e43 h68 h53 h66 (by decide +kernel)
  have h66 : z 66 ∈ [0,38] := rightStep r.e43 h68 h53 h66 (by decide +kernel)
  have h63 : z 63 ∈ [49] := midStep r.e45 h71 h63 h69 (by decide +kernel)
  have h59 : z 59 ∈ [0,49] := midStep r.e46 h72 h59 h67 (by decide +kernel)
  have h67 : z 67 ∈ [0,49] := rightStep r.e46 h72 h59 h67 (by decide +kernel)
  have h74 : (z 19 + z 21) ∈ [0,38,49,87,98] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
  have h51 : z 51 ∈ [38,49,87] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
  have h58 : z 58 ∈ [38,49,87] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
  have h60 : z 60 ∈ [49] := leftStep r.e39 h60 h62 h63 (by decide +kernel)
  have h58 : z 58 ∈ [49,87] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
  have h61 : z 61 ∈ [0,38] := rightStep r.e38 h58 h60 h61 (by decide +kernel)
  have h57 : z 57 ∈ [49,87,98] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
  rcases divide h67 with h67|h67
  · have h65 : z 65 ∈ [38] := leftStep r.e42 h65 h66 h67 (by decide +kernel)
    have h66 : z 66 ∈ [38] := midStep r.e42 h65 h66 h67 (by decide +kernel)
    have h53 : z 53 ∈ [0] := midStep r.e43 h68 h53 h66 (by decide +kernel)
    have h59 : z 59 ∈ [49] := midStep r.e46 h72 h59 h67 (by decide +kernel)
    have h51 : z 51 ∈ [38,49] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
    have h52 : z 52 ∈ [38,49] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h57 : z 57 ∈ [98] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h58 : z 58 ∈ [49] := midStep r.e37 h57 h58 h59 (by decide +kernel)
    have h61 : z 61 ∈ [0] := rightStep r.e38 h58 h60 h61 (by decide +kernel)
    have h50 : z 50 ∈ [38,49] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h64 : z 64 ∈ [38] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
    have h47 : z 47 ∈ [38,49] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h49 : z 49 ∈ [0] := midStep r.e31 h47 h49 h50 (by decide +kernel)
    have h44 : z 44 ∈ [38,49] := midStep r.e32 h51 h44 h49 (by decide +kernel)
    have h45 : z 45 ∈ [49] := midStep r.e36 h57 h45 h55 (by decide +kernel)
    have h55 : z 55 ∈ [49] := rightStep r.e36 h57 h45 h55 (by decide +kernel)
    have h50 : z 50 ∈ [38] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h43 : z 43 ∈ [87] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h44 : z 44 ∈ [38] := midStep r.e27 h43 h44 h45 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [38,49,76,87,98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h47 : z 47 ∈ [38] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h51 : z 51 ∈ [38] := leftStep r.e32 h51 h44 h49 (by decide +kernel)
    have h52 : z 52 ∈ [38] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h54 : z 54 ∈ [38,87] := leftStep r.e34 h54 h48 h52 (by decide +kernel)
    have h48 : z 48 ∈ [0,49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    exact clash r.e35 h54 h55 h56 (by decide +kernel)
  · have h65 : z 65 ∈ [49] := leftStep r.e42 h65 h66 h67 (by decide +kernel)
    have h66 : z 66 ∈ [0] := midStep r.e42 h65 h66 h67 (by decide +kernel)
    have h53 : z 53 ∈ [38] := midStep r.e43 h68 h53 h66 (by decide +kernel)
    have h59 : z 59 ∈ [0] := midStep r.e46 h72 h59 h67 (by decide +kernel)
    have h51 : z 51 ∈ [38,87] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
    have h52 : z 52 ∈ [0,49] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h57 : z 57 ∈ [49,87] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h64 : z 64 ∈ [49] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
    have h50 : z 50 ∈ [49] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h61 : z 61 ∈ [0] := rightStep r.e40 h64 h50 h61 (by decide +kernel)
    have h47 : z 47 ∈ [49] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h49 : z 49 ∈ [0] := midStep r.e31 h47 h49 h50 (by decide +kernel)
    have h51 : z 51 ∈ [38] := leftStep r.e32 h51 h44 h49 (by decide +kernel)
    have h44 : z 44 ∈ [38] := midStep r.e32 h51 h44 h49 (by decide +kernel)
    have h52 : z 52 ∈ [0] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h54 : z 54 ∈ [38,49] := leftStep r.e34 h54 h48 h52 (by decide +kernel)
    have h48 : z 48 ∈ [38,49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    have h55 : z 55 ∈ [38,49] := midStep r.e35 h54 h55 h56 (by decide +kernel)
    have h58 : z 58 ∈ [49] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
    have h43 : z 43 ∈ [38,87] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h45 : z 45 ∈ [0,49] := rightStep r.e27 h43 h44 h45 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [87,98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h57 : z 57 ∈ [49] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h46 : z 46 ∈ [38,49,87] := rightStep r.e29 h75 h38 h46 (by decide +kernel)
    have h45 : z 45 ∈ [0] := midStep r.e36 h57 h45 h55 (by decide +kernel)
    have h55 : z 55 ∈ [49] := rightStep r.e36 h57 h45 h55 (by decide +kernel)
    have h43 : z 43 ∈ [38] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h54 : z 54 ∈ [49] := leftStep r.e35 h54 h55 h56 (by decide +kernel)
    have h28 : z 28 ∈ [0,38] := midStep r.e26 h43 h28 h41 (by decide +kernel)
    have h41 : z 41 ∈ [0,38] := rightStep r.e26 h43 h28 h41 (by decide +kernel)
    have h48 : z 48 ∈ [49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    have h40 : z 40 ∈ [38,49,87] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h38 : z 38 ∈ [49] := midStep r.e29 h75 h38 h46 (by decide +kernel)
    have h46 : z 46 ∈ [49] := rightStep r.e29 h75 h38 h46 (by decide +kernel)
    have h35 : z 35 ∈ [49] := leftStep r.e22 h35 h37 h38 (by decide +kernel)
    have h37 : z 37 ∈ [0] := midStep r.e22 h35 h37 h38 (by decide +kernel)
    have h40 : z 40 ∈ [38,49] := leftStep r.e24 h40 h37 h39 (by decide +kernel)
    have h39 : z 39 ∈ [38,49] := rightStep r.e24 h40 h37 h39 (by decide +kernel)
    have h34 : z 34 ∈ [0,49] := midStep r.e28 h46 h34 h42 (by decide +kernel)
    have h42 : z 42 ∈ [0,49] := rightStep r.e28 h46 h34 h42 (by decide +kernel)
    have h33 : z 33 ∈ [49,87] := leftStep r.e21 h33 h35 h36 (by decide +kernel)
    have h36 : z 36 ∈ [0,38] := rightStep r.e21 h33 h35 h36 (by decide +kernel)
    have h32 : z 32 ∈ [49,87,98] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
    rcases divide h42 with h42|h42
    · have h40 : z 40 ∈ [38] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
      have h41 : z 41 ∈ [38] := midStep r.e25 h40 h41 h42 (by decide +kernel)
      have h28 : z 28 ∈ [0] := midStep r.e26 h43 h28 h41 (by decide +kernel)
      have h34 : z 34 ∈ [49] := midStep r.e28 h46 h34 h42 (by decide +kernel)
      have h27 : z 27 ∈ [38,49] := midStep r.e16 h25 h27 h28 (by decide +kernel)
      have h2 : z 2 ∈ [0] := midStep r.e17 h29 h2 h27 (by decide +kernel)
      have h32 : z 32 ∈ [98] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
      have h33 : z 33 ∈ [49] := midStep r.e20 h32 h33 h34 (by decide +kernel)
      have h36 : z 36 ∈ [0] := rightStep r.e21 h33 h35 h36 (by decide +kernel)
      have h20 : z 20 ∈ [38,49] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      have h39 : z 39 ∈ [38] := rightStep r.e24 h40 h37 h39 (by decide +kernel)
      have h18 : z 18 ∈ [38,49] := leftStep r.e10 h18 h19 h20 (by decide +kernel)
      have h19 : z 19 ∈ [0] := midStep r.e10 h18 h19 h20 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [0,38,49,87] := leftStep r.e13 h74 h19 h21 (by decide +kernel)
      have h24 : z 24 ∈ [49] := midStep r.e19 h32 h24 h30 (by decide +kernel)
      have h30 : z 30 ∈ [49] := rightStep r.e19 h32 h24 h30 (by decide +kernel)
      have h20 : z 20 ∈ [38] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      have h18 : z 18 ∈ [38] := leftStep r.e10 h18 h19 h20 (by decide +kernel)
      have h22 : z 22 ∈ [87,98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h29 : z 29 ∈ [49] := leftStep r.e18 h29 h30 h31 (by decide +kernel)
      have h11 : z 11 ∈ [0,38] := midStep r.e9 h18 h11 h16 (by decide +kernel)
      have h16 : z 16 ∈ [0,38] := rightStep r.e9 h18 h11 h16 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [38,49,87] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
      have h21 : z 21 ∈ [38,49,87] := rightStep r.e13 h74 h19 h21 (by decide +kernel)
      have h27 : z 27 ∈ [49] := rightStep r.e17 h29 h2 h27 (by decide +kernel)
      have h9 : z 9 ∈ [38,49,87] := leftStep r.e4 h9 h10 h11 (by decide +kernel)
      have h15 : z 15 ∈ [38,49,87] := leftStep r.e8 h15 h16 h17 (by decide +kernel)
      have h25 : z 25 ∈ [49] := leftStep r.e16 h25 h27 h28 (by decide +kernel)
      have h23 : z 23 ∈ [49] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
      have h22 : z 22 ∈ [98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h14 : z 14 ∈ [49] := midStep r.e12 h22 h14 h74 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [49] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
      have h21 : z 21 ∈ [49] := rightStep r.e13 h74 h19 h21 (by decide +kernel)
      have h12 : z 12 ∈ [49] := leftStep r.e6 h12 h13 h14 (by decide +kernel)
      have h13 : z 13 ∈ [0] := midStep r.e6 h12 h13 h14 (by decide +kernel)
      have h15 : z 15 ∈ [38,49] := leftStep r.e7 h15 h8 h13 (by decide +kernel)
      have h8 : z 8 ∈ [38,49] := midStep r.e7 h15 h8 h13 (by decide +kernel)
      have h4 : z 4 ∈ [0,49] := midStep r.e11 h21 h4 h17 (by decide +kernel)
      have h17 : z 17 ∈ [0,49] := rightStep r.e11 h21 h4 h17 (by decide +kernel)
      have h5 : z 5 ∈ [38,49] := leftStep r.e2 h5 h7 h8 (by decide +kernel)
      have h7 : z 7 ∈ [0] := midStep r.e2 h5 h7 h8 (by decide +kernel)
      have h9 : z 9 ∈ [38,49] := leftStep r.e3 h9 h3 h7 (by decide +kernel)
      have h3 : z 3 ∈ [38,49] := midStep r.e3 h9 h3 h7 (by decide +kernel)
      have h6 : z 6 ∈ [0,49] := midStep r.e5 h12 h6 h10 (by decide +kernel)
      have h10 : z 10 ∈ [0,49] := rightStep r.e5 h12 h6 h10 (by decide +kernel)
      have h0 : z 0 ∈ [38,49,87] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
      have h1 : z 1 ∈ [38,49,87] := leftStep r.e1 h1 h5 h6 (by decide +kernel)
      rcases divide h17 with h17|h17
      · have h15 : z 15 ∈ [38] := leftStep r.e8 h15 h16 h17 (by decide +kernel)
        have h16 : z 16 ∈ [38] := midStep r.e8 h15 h16 h17 (by decide +kernel)
        have h11 : z 11 ∈ [0] := midStep r.e9 h18 h11 h16 (by decide +kernel)
        have h4 : z 4 ∈ [49] := midStep r.e11 h21 h4 h17 (by decide +kernel)
        have h0 : z 0 ∈ [87] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
        have h3 : z 3 ∈ [38] := midStep r.e0 h0 h3 h4 (by decide +kernel)
        have h9 : z 9 ∈ [38] := leftStep r.e3 h9 h3 h7 (by decide +kernel)
        exact clash r.e4 h9 h10 h11 (by decide +kernel)
      · have h15 : z 15 ∈ [49] := leftStep r.e8 h15 h16 h17 (by decide +kernel)
        have h16 : z 16 ∈ [0] := midStep r.e8 h15 h16 h17 (by decide +kernel)
        have h11 : z 11 ∈ [38] := midStep r.e9 h18 h11 h16 (by decide +kernel)
        have h4 : z 4 ∈ [0] := midStep r.e11 h21 h4 h17 (by decide +kernel)
        have h0 : z 0 ∈ [38,49] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
        have h9 : z 9 ∈ [38] := leftStep r.e4 h9 h10 h11 (by decide +kernel)
        have h10 : z 10 ∈ [0] := midStep r.e4 h9 h10 h11 (by decide +kernel)
        have h6 : z 6 ∈ [49] := midStep r.e5 h12 h6 h10 (by decide +kernel)
        have h8 : z 8 ∈ [49] := midStep r.e7 h15 h8 h13 (by decide +kernel)
        have h1 : z 1 ∈ [87] := leftStep r.e1 h1 h5 h6 (by decide +kernel)
        have h5 : z 5 ∈ [38] := midStep r.e1 h1 h5 h6 (by decide +kernel)
        exact clash r.e2 h5 h7 h8 (by decide +kernel)
    · have h40 : z 40 ∈ [49] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
      have h41 : z 41 ∈ [0] := midStep r.e25 h40 h41 h42 (by decide +kernel)
      have h28 : z 28 ∈ [38] := midStep r.e26 h43 h28 h41 (by decide +kernel)
      have h34 : z 34 ∈ [0] := midStep r.e28 h46 h34 h42 (by decide +kernel)
      have h25 : z 25 ∈ [38] := leftStep r.e16 h25 h27 h28 (by decide +kernel)
      have h27 : z 27 ∈ [0] := midStep r.e16 h25 h27 h28 (by decide +kernel)
      have h2 : z 2 ∈ [38,49] := midStep r.e17 h29 h2 h27 (by decide +kernel)
      have h32 : z 32 ∈ [49,87] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
      have h39 : z 39 ∈ [49] := rightStep r.e24 h40 h37 h39 (by decide +kernel)
      have h23 : z 23 ∈ [38] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
      have h20 : z 20 ∈ [49] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      have h36 : z 36 ∈ [0] := rightStep r.e23 h39 h20 h36 (by decide +kernel)
      have h18 : z 18 ∈ [49] := leftStep r.e10 h18 h19 h20 (by decide +kernel)
      have h19 : z 19 ∈ [0] := midStep r.e10 h18 h19 h20 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [0,38,49,87] := leftStep r.e13 h74 h19 h21 (by decide +kernel)
      have h22 : z 22 ∈ [87] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h24 : z 24 ∈ [49] := rightStep r.e14 h22 h23 h24 (by decide +kernel)
      have h32 : z 32 ∈ [87] := leftStep r.e19 h32 h24 h30 (by decide +kernel)
      have h30 : z 30 ∈ [38] := rightStep r.e19 h32 h24 h30 (by decide +kernel)
      have h33 : z 33 ∈ [87] := midStep r.e20 h32 h33 h34 (by decide +kernel)
      exact clash r.e21 h33 h35 h36 (by decide +kernel)

end Msverify.Toll
