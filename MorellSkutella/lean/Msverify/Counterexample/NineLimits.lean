/- Limits of the local sufficient inequalities for the two parts in Nine.md. -/
import Msverify.Counterexample.NineGraph

namespace Msverify.Nine.Local

open Case Link Spur

def balancesT (D c v : ℝ) (x : Link → ℝ) : Prop :=
  x e1 = D ∧
  x e2 = D ∧
  x e3 = c ∧
  x e0 = v ∧
  x e30 + x e35 = 2*D+c+v ∧
  x e3 = x e4 + x e5 ∧
  x e1 = x e6 + x e7 ∧
  x e8 = x e5 + x e7 ∧
  x e9 = x e0 + x e8 ∧
  x e2 = x e10 + x e11 ∧
  x e10 = x e12 + x e13 ∧
  x e14 = x e4 + x e13 ∧
  x e14 = x e15 + x e16 ∧
  x e17 = x e6 + x e16 ∧
  x e18 = x e9 + x e15 ∧
  x e17 = x e19 + x e20 ∧
  x e18 = x e21 + x e22 ∧
  x e23 = x e11 + x e22 ∧
  x e23 = x e24 + x e25 ∧
  x e26 = x e19 + x e25 ∧
  x e21 = x e27 + x e28 ∧
  x e29 = x e20 + x e28 ∧
  x e29 = x e30 + x e31 ∧
  x e32 = x e26 + x e31 ∧
  x e33 = x e27 + x e32 ∧
  x e34 = x e12 + x e33 ∧
  x e35 = x e24 + x e34

def signsT (D c : ℝ) (x : Link → ℝ) : Prop :=
  D < x e8 ∧
  D < x e14 ∧
  D < x e32 ∧
  x e17 < D ∧
  x e21 < D ∧
  x e23 < D ∧
  x e16 < c ∧
  x e26 < c ∧
  x e29 < c ∧
  x e18 < D+c ∧
  D+c < x e33 ∧
  x e34 < 2*D ∧
  x e35 < 2*D+c

def meetsT (D c v : ℝ) (x : Link → ℝ) : Prop :=
  0 < c ∧ c ≤ D ∧ 0 < v ∧ (∀ a, 0 < x a) ∧
  balancesT D c v x ∧ signsT D c x

set_option maxHeartbeats 700000 in
theorem limitT {D c v : ℝ} {x : Link → ℝ} (h : meetsT D c v x) :
    2*v < D := by
  obtain ⟨_,_,_,_,hb,hs⟩ := h
  unfold balancesT at hb
  unfold signsT at hs
  linarith only [hb,hs]

def incrementT : Link → ℝ
  | e0 => 2
  | e1 => 4
  | e2 => 4
  | e3 => 3
  | e4 => 2
  | e5 => 1
  | e6 => 1
  | e7 => 3
  | e8 => 4
  | e9 => 6
  | e10 => 3
  | e11 => 1
  | e12 => 1
  | e13 => 2
  | e14 => 4
  | e15 => 1
  | e16 => 3
  | e17 => 4
  | e18 => 7
  | e19 => 2
  | e20 => 2
  | e21 => 4
  | e22 => 3
  | e23 => 4
  | e24 => 3
  | e25 => 1
  | e26 => 3
  | e27 => 3
  | e28 => 1
  | e29 => 3
  | e30 => 2
  | e31 => 1
  | e32 => 4
  | e33 => 7
  | e34 => 8
  | e35 => 11

set_option maxHeartbeats 1600000 in
theorem familyT (r : Case) (n : ℕ) :
    meetsT (high r+4*n) (low r+3*n) (longMass r e0+2*n)
      (fun j => longMass r j + n*incrementT j) := by
  have hn : (0:ℝ) ≤ n := by positivity
  cases r <;> refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro j; cases j)
  all_goals norm_num [high,low,longMass,incrementT,balancesT,signsT]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem approachesT (r : Case) (δ : ℝ) (hd : 0 < δ) :
    ∃ n : ℕ, 1/2 - δ < (longMass r e0+2*n) / (high r+4*n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (5/δ)
  have h := (div_lt_iff₀ hd).mp hn
  refine ⟨n,?_⟩
  cases r <;> rw [lt_div_iff₀ (by simp only [high]; positivity)]
  all_goals simp only [longMass,high]
  all_goals nlinarith

def balancesU (D c v : ℝ) (x : Spur → ℝ) : Prop :=
  x f1 = D ∧
  x f2 = c ∧
  x f0 = v ∧
  x f19 + x f21 = D+c+v ∧
  x f2 = x f3 + x f4 ∧
  x f3 = x f5 + x f6 ∧
  x f1 = x f7 + x f8 ∧
  x f9 = x f4 + x f8 ∧
  x f9 = x f10 + x f11 ∧
  x f12 = x f0 + x f11 ∧
  x f12 = x f13 + x f14 ∧
  x f15 = x f5 + x f14 ∧
  x f16 = x f6 + x f15 ∧
  x f16 = x f17 + x f18 ∧
  x f19 = x f7 + x f17 ∧
  x f20 = x f10 + x f18 ∧
  x f21 = x f13 + x f20

def signsU (D c : ℝ) (x : Spur → ℝ) : Prop :=
  D < x f9 ∧
  D < x f16 ∧
  x f12 < c ∧
  x f17 < c ∧
  x f20 < c ∧
  x f19 < D ∧
  x f21 < D

def meetsU (D c v : ℝ) (x : Spur → ℝ) : Prop :=
  0 < c ∧ c ≤ D ∧ 0 < v ∧ (∀ a, 0 < x a) ∧
  balancesU D c v x ∧ signsU D c x

set_option maxHeartbeats 700000 in
theorem limitU {D c v : ℝ} {x : Spur → ℝ} (h : meetsU D c v x) :
    4*v < D := by
  obtain ⟨_,_,_,_,hb,hs⟩ := h
  unfold balancesU at hb
  unfold signsU at hs
  linarith only [hb,hs]

def incrementU : Spur → ℝ
  | f0 => 1
  | f1 => 4
  | f2 => 3
  | f3 => 2
  | f4 => 1
  | f5 => 0
  | f6 => 2
  | f7 => 1
  | f8 => 3
  | f9 => 4
  | f10 => 2
  | f11 => 2
  | f12 => 3
  | f13 => 1
  | f14 => 2
  | f15 => 2
  | f16 => 4
  | f17 => 3
  | f18 => 1
  | f19 => 4
  | f20 => 3
  | f21 => 4

set_option maxHeartbeats 1600000 in
theorem familyU (n : ℕ) :
    meetsU (47+4*n) (36+3*n) (9+1*n)
      (fun j => shortMass j + n*incrementU j) := by
  have hn : (0:ℝ) ≤ n := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro j; cases j)
  all_goals norm_num [shortMass,incrementU,balancesU,signsU]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem approachesU (δ : ℝ) (hd : 0 < δ) :
    ∃ n : ℕ, 1/4 - δ < (9+1*n) / (47+4*n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (5/δ)
  have h := (div_lt_iff₀ hd).mp hn
  refine ⟨n,?_⟩
  rw [lt_div_iff₀ (by positivity)]
  all_goals nlinarith

theorem inadequate {D u v w : ℝ} (hT : 2*u < D) (hU : 4*v < D) (hV : 4*w < D) :
    u+v+w < D := by linarith

theorem inadequate_four {D u v w z : ℝ} (ha : 4*u < D) (hb : 4*v < D)
    (hc : 4*w < D) (hd : 4*z < D) : u+v+w+z < D := by linarith

end Msverify.Nine.Local
