/- The obstruction is local. A path can cross between any available arcs.
   We use only conservation, the weak inequalities and two gaps in the
   set of possible arc loads. -/
import Msverify.EstablishedBounds.UnboundedInput

namespace Msverify.Unbounded

variable {d u v h : ℤ} {a : ℕ} {x y : Fin a → ℤ}

structure Chunk (d y : ℤ) : Prop where
  nn : 0 ≤ y
  min : y = 0 ∨ d - 4 ≤ y
  jump : y ≤ d ∨ 2*d - 4 ≤ y
  triple : y ≤ 2*d ∨ 3*d - 4 ≤ y

structure Fits (d : ℤ) (x y : Fin a → ℤ) : Prop where
  qty : ∀ e, Chunk d (y e)
  box : ∀ e, x e - d ≤ y e ∧ y e ≤ x e + d

theorem split_one (hd : 21 ≤ d) (hu : Chunk d u) (hv : Chunk d v) (l : u + v ≤ d) :
    u = 0 ∨ v = 0 := by
  have := hu.min
  have := hv.min
  omega

theorem split_two (hd : 21 ≤ d) (hu : Chunk d u) (hv : Chunk d v)
    (l : u + v = 2*d) (lu : u < 2*d) (lv : v < 2*d) :
    u = d ∧ v = d := by
  have := hu.min
  have := hv.min
  have := hu.jump
  have := hv.jump
  omega

def forced (d : ℤ) : Fin 4 → ℤ := ![d,d-4,d,d]

/-- Either H uses the priced arc or P forces four boundary loads. -/
theorem start {w : Fin 23 → ℤ} (hd : 21 ≤ d)
    (r : RP w (qty d)) (f : Fits d (px d) w) :
    w 22 = d ∨ edge pt w = forced d := by
  have h0 : d = w 0 + w 22 := r.H
  have h1 : d = w 1 := r.A
  have h2 : d = w 2 := r.B
  have h3 : d - 4 = w 3 := r.C
  rcases split_one hd (f.qty 0) (f.qty 22) h0.ge with e|e
  · left; omega
  right
  have used : w 0 = d := by omega
  have b8 : 0 < w 8 := by have := (f.box 8).1; simp [px] at this; omega
  have b14 : 0 < w 14 := by have := (f.box 14).1; simp [px] at this; omega
  have b16 : w 16 < 2*d-4 := by have := (f.box 16).2; simp [px] at this; omega
  have b17 : w 17 < 2*d := by have := (f.box 17).2; simp [px] at this; omega
  have b18 : w 18 < 3*d-4 := by have := (f.box 18).2; simp [px] at this; omega
  have b19 : w 19 < 2*d := by have := (f.box 19).2; simp [px] at this; omega
  have b21 : w 21 < 2*d := by have := (f.box 21).2; simp [px] at this; omega
  have n15 := (f.qty 15).nn
  have n12 := (f.qty 12).nn
  have n11 := (f.qty 11).nn
  have n13 := (f.qty 13).nn
  have a4 := r.a4
  have a5 := r.a5
  have a7 := r.a7
  have a8 := r.a8
  have a9 := r.a9
  have a11 := r.a11
  have m5 := r.m5
  have m6 := r.m6
  have m8 := r.m8
  have m9 := r.m9
  have m10 := r.m10
  have m11 := r.m11
  have s4 := split_one hd (f.qty 4) (f.qty 5) (by omega)
  have s5 := split_one hd (f.qty 6) (f.qty 7) (by omega)
  have s7 := split_one hd (f.qty 10) (f.qty 11) (by omega)
  have s8 := split_one hd (f.qty 12) (f.qty 13) (by omega)
  have pair : w 4 = d-4 ∧ w 7 = d := by
    have s9 := split_one hd (f.qty 15) (f.qty 16) (by
      have := (f.qty 15).min
      by_cases c : w 5 = 0
      · have := (f.qty 16).jump
        omega
      omega)
    omega
  have low : w 15 = 0 := by have := (f.qty 15).min; omega
  have both := split_two hd (f.qty 19) (f.qty 20) (by omega) b19 (by omega)
  rw [edgeP]
  funext i
  fin_cases i <;> simp [forced] <;> omega


set_option maxHeartbeats 2500000 in
/-- A middle block preserves the four forced loads. -/
theorem step {w : Fin 38 → ℤ} (hd : 21 ≤ d) (hh : 3 ≤ h ∧ h ≤ d - 19)
    (r : RM w (forced d)) (f : Fits d (mx d h) w) :
    edge mt w = forced d := by
  have b4 : 0 < w 4 := by have := (f.box 4).1; simp [mx] at this; omega
  have b12 : 0 < w 12 := by have := (f.box 12).1; simp [mx] at this; omega
  have b16 : 0 < w 16 := by have := (f.box 16).1; simp [mx] at this; omega
  have b25 : d-4 < w 25 := by have := (f.box 25).1; simp [mx] at this; omega
  have b28 : d < w 28 := by have := (f.box 28).1; simp [mx] at this; omega
  have b5 : w 5 < 2*d-4 := by have := (f.box 5).2; simp [mx] at this; omega
  have b7 : w 7 < 2*d-4 := by have := (f.box 7).2; simp [mx] at this; omega
  have b10 : w 10 < 2*d := by have := (f.box 10).2; simp [mx] at this; omega
  have b11 : w 11 < 3*d-4 := by have := (f.box 11).2; simp [mx] at this; omega
  have b17 : w 17 < 2*d-4 := by have := (f.box 17).2; simp [mx] at this; omega
  have b19 : w 19 < 2*d-4 := by have := (f.box 19).2; simp [mx] at this; omega
  have b20 : w 20 < 2*d := by have := (f.box 20).2; simp [mx] at this; omega
  have b22 : w 22 < 2*d := by have := (f.box 22).2; simp [mx] at this; omega
  have b29 : w 29 < 3*d-4 := by have := (f.box 29).2; simp [mx] at this; omega
  have b31 : w 31 < 2*d-4 := by have := (f.box 31).2; simp [mx] at this; omega
  have b32 : w 32 < 2*d := by have := (f.box 32).2; simp [mx] at this; omega
  have b35 : w 35 < 2*d := by have := (f.box 35).2; simp [mx] at this; omega
  have b36 : w 36 < 2*d := by have := (f.box 36).2; simp [mx] at this; omega
  have b37 : w 37 < 2*d := by have := (f.box 37).2; simp [mx] at this; omega
  have n21 := (f.qty 21).nn
  have n23 := (f.qty 23).nn
  have n24 := (f.qty 24).nn
  have n26 := (f.qty 26).nn
  have n27 := (f.qty 27).nn

  have m14 : w 7 = w 6 + d := r.m14
  have a13 : d-4 = w 2 + w 3 := r.a13
  have a18 : d = w 14 + w 15 := r.a18
  have a12 : d = w 0 + w 1 := r.a12
  rcases r with ⟨_,_,_,_,m13,a14,a15,m15,m16,a17,m18,a19,m19,a20,m20,a21,
      m21,a22,m22,a23,m23,m24,a26,m26,a29⟩
  have e6 : w 6 = 0 := by
    have l := (f.qty 6).min
    clear * - l b7 m14
    omega
  have small : w 4 ≤ d := by
    have l := (f.qty 5).jump
    clear * - l b5 e6 a14
    omega
  have s12 := split_one hd (f.qty 0) (f.qty 1) a12.ge
  have s13 := split_one hd (f.qty 2) (f.qty 3) (by clear * - a13; omega)
  have s18 := split_one hd (f.qty 14) (f.qty 15) a18.ge
  have s26 := split_one hd (f.qty 0) (f.qty 3) (by clear * - m13 small; omega)
  have s27 := split_one hd (f.qty 8) (f.qty 9) (by clear * - small a14 e6 a15; omega)
  -- Branch where original row 22 carries D.
  by_cases e0 : w 0 ≠ 0
  · have e1 : w 1 = 0 := s12.resolve_left e0
    have e3 : w 3 = 0 := s26.resolve_left e0
    have e2 : w 2 = d-4 := by clear * - e3 a13; omega
    have e5 : w 5 = d := by clear * - e1 e3 e6 a12 m13 a14; omega
    have e9 : w 9 = 0 := by clear * - s27 e5 a15 b10 m15 m14 e6; omega
    have e8 : w 8 = d := by clear * - e9 e5 a15; omega
    have e11 : w 11 = d := by clear * - e9 e1 e6 m14 m15 m16; omega
    have e18 : w 18 = 0 := by
      have l := (f.qty 18).min
      clear * - l e8 m19 b19
      omega
    have e15 : w 15 = 0 := by clear * - m18 a19 e2 e18 b17 s18 a18; omega
    have e17 : w 17 = d-4 := by clear * - e15 e18 m18 a19 e2; omega
    have s17 := split_one hd (f.qty 12) (f.qty 13) (by clear * - a17 e11; omega)
    have e12 : w 12 = d := by clear * - s17 b12 e11 a17; omega
    have s20 := split_one hd (f.qty 20) (f.qty 21) (by clear * - e12 a20; omega)
    have s21 := split_one hd (f.qty 23) (f.qty 24) (by clear * - e12 a20 n21 a21; omega)
    have e25 : w 25 = 2*d-4 := by
      clear * - e17 e12 a20 m20 a21 m21 s20 s21 b25 n23 n24
      omega
    have e30 : w 30 = 0 := by
      have l := (f.qty 30).min
      clear * - l e8 e18 m19 m23 b31
      omega
    have s22 := split_one hd (f.qty 26) (f.qty 27) (by clear * - a22 e15 a18; omega)
    clear * - e8 e18 m19 m23 e30 m24 s22 e15 a18 a22 e25 m22 a23 b29 b32
    omega
  -- Original row 25 carries d-4. The two heavy paths persist.
  have z0 : w 0 = 0 := not_not.mp e0
  have e1 : w 1 = d := by clear * - z0 a12; omega
  have e2 : w 2 = 0 := by clear * - z0 m13 b4 s13; omega
  have e5 : w 5 = d-4 := by clear * - z0 e2 a13 m13 e6 a14; omega
  have e9 : w 9 = 0 := by clear * - s27 e5 a15 e1 m14 e6 m15 m16 b11; omega
  have e8 : w 8 = d-4 := by clear * - e5 e9 a15; omega
  have e11 : w 11 = 2*d := by clear * - e1 m14 e6 m15 m16 e9; omega
  have e14 : w 14 = 0 := by clear * - b16 e2 m18 s18; omega
  have e16 : w 16 = d := by clear * - e2 e14 m18 a18; omega
  have s19 := split_one hd (f.qty 17) (f.qty 18) (by clear * - e16 a19; omega)
  have e18 : w 18 = 0 := by clear * - s19 a19 e16 e8 m19 b19; omega
  have e17 : w 17 = d := by clear * - e16 e18 a19; omega
  have e21 : w 21 = 0 := by
    have l : w 21 < d := by clear * - e17 m20 b22; omega
    by_contra hn
    have min := (f.qty 21).min
    by_cases z13 : w 13 = 0
    · have both := split_two hd (f.qty 20) (f.qty 21)
        (by clear * - e11 a17 z13 a20; omega) b20 (by clear * - l hd; omega)
      exact l.ne both.2
    have min13 := (f.qty 13).min
    have low : w 20 = 0 := by
      have min20 := (f.qty 20).min
      clear * - min13 z13 min hn min20 hd e11 a17 a20
      omega
    have both := split_two hd (f.qty 13) (f.qty 21)
      (by clear * - e11 a17 low a20; omega) (by clear * - e11 b12 a17; omega)
      (by clear * - l hd; omega)
    exact l.ne both.2
  have two := split_two hd (f.qty 12) (f.qty 13) (by clear * - a17 e11; omega)
    (by clear * - a20 b20 e21; omega) (by clear * - a17 e11 b12; omega)
  have s21 := split_one hd (f.qty 23) (f.qty 24) (by clear * - a21 a20 e21 two; omega)
  have e26 : w 26 = 0 ∧ w 27 = 0 := by clear * - a22 n26 n27 e14; omega
  have e28 : w 28 = 2*d := by
    clear * - e17 m20 e21 a20 two a21 s21 m21 e26 m22 b28
    omega
  have e30 : w 30 = 0 := by
    have l : w 30 < d := by clear * - e8 m19 e18 m23 b31; omega
    by_contra hn
    have min := (f.qty 30).min
    have both := split_two hd (f.qty 29) (f.qty 30) (by clear * - e28 a23; omega)
      (by clear * - hd e28 a23 min hn; omega) (by clear * - hd l; omega)
    exact l.ne both.2
  have e29 : w 29 = 2*d := by clear * - e28 e30 a23; omega
  have e34 : w 34 = 0 := by
    have l : w 34 < d := by clear * - two m26 b35; omega
    by_contra hn
    have min := (f.qty 34).min
    have both := split_two hd (f.qty 33) (f.qty 34) (by clear * - e29 a26; omega)
      (by clear * - hd e29 a26 min hn; omega) (by clear * - hd l; omega)
    exact l.ne both.2
  have pair := split_two hd (f.qty 36) (f.qty 37) (by clear * - a26 a29 e29 e34; omega) b36 b37
  rw [edgeM]
  clear * - pair m26 two e34 e8 e18 m19 e30 m23 e26 m24
  funext i
  fin_cases i <;> simp [forced] <;> omega


/-- The terminal block cannot accommodate the four boundary loads. -/
theorem finish {w : Fin 15 → ℤ} (hd : 21 ≤ d)
    (r : RT w (forced d)) (f : Fits d (tx d) w) : False := by
  have b11 : 0 < w 11 := by have := (f.box 11).1; simp [tx] at this; omega
  have b12 : d-4 < w 12 := by have := (f.box 12).1; simp [tx] at this; omega
  have b4 : w 4 < 2*d-4 := by have := (f.box 4).2; simp [tx] at this; omega
  have b8 : w 8 < 2*d-4 := by have := (f.box 8).2; simp [tx] at this; omega
  have b13 : w 13 < 3*d := by have := (f.box 13).2; simp [tx] at this; omega
  have b14 : w 14 < 4*d-4 := by have := (f.box 14).2; simp [tx] at this; omega
  have n9 := (f.qty 9).nn
  have n10 := (f.qty 10).nn
  have m33 : w 13 = w 12 + d := r.m33
  have a25 : d-4 = w 0 + w 1 := r.a25
  have a30 : d = w 6 + w 7 := r.a30
  have a27 : d = w 2 + w 3 := r.a27
  rcases r with ⟨_,_,_,_,m27,m28,m30,a31,m31,m32,m34⟩
  have used : 0 < w 9 := by omega
  have s30 := split_one hd (f.qty 6) (f.qty 7) a30.ge
  have s27 := split_one hd (f.qty 2) (f.qty 3) a27.ge
  rcases split_one hd (f.qty 0) (f.qty 1) (by clear * - a25; omega) with e0|e1
  · have e7 : w 7 = 0 := by clear * - e0 a25 a30 s30 m30 b8; omega
    have e2 : w 2 = 0 := by clear * - s27 used n10 m27 m28 e0 a31; omega
    have s31 := split_one hd (f.qty 9) (f.qty 10)
      (by clear * - m27 m28 e0 a31 e2 a27; omega)
    omega
  have e3 : w 3 = 0 := by clear * - e1 a25 a27 s27 m27 b4; omega
  have s31 := split_one hd (f.qty 9) (f.qty 10)
    (by clear * - m27 m28 e1 a31 e3 a25; omega)
  omega

end Msverify.Unbounded
