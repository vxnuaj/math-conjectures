/- Alternative four-terminal witness. See SharperFour.md for scope.
   Reuses Toll's graph incidence, integer conservation rules and exact
   finite intersection lemmas. No external certificate is imported. -/
import Msverify.Counterexample.Four

namespace Msverify.Sharper
open Finset Toll Toll.Circuit

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

-- false = first chain, true = second.
def count (c : Bool) : ℕ := if c then 207 else 140
def residual (c : Bool) : ℤ := if c then 742 else 809
def init (c : Bool) : Wire → ℤ := if c then ![
  345,345,53,334,11,334,11,13,321,347,323,24,334,26,308,
  347,13,334,37,29,8,345,682,379,303,334,45,294,40,347,
  345,2,648,345,303,19,326,13,6,334,347,305,42,345,334,
  11,345,334,17,13,321,347,330,17,347,345,2,356,40,316,
  27,13,13,14,334,347,317,30,334,333,1,347,346,693] else ![
  334,334,142,257,77,257,77,90,167,347,180,167,257,180,77,
  347,90,257,257,205,52,334,616,347,269,257,90,205,52,347,
  334,13,603,334,269,129,205,90,39,257,347,282,65,334,257,
  77,334,194,179,90,104,347,168,179,347,334,13,411,334,77,
  257,77,166,91,181,347,78,269,257,256,1,347,346,693]
def step : Wire → ℤ := ![
  0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,1,-1,0,1,-1,1,0,
  0,0,-1,0,-1,0,0,0,0,0,0,-1,1,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def mass (c : Bool) (k : ℕ) (e : Wire) : ℤ := init c e + (k:ℤ) * step e

def mode (c : Bool) (j : ℤ) := if c then j = 346 else j = 346 ∨ j = 335
def weighted (c : Bool) (j a b d : ℤ) := 346*a + j*b + (if c then 335 else 269)*d
def okLoad {A : Type} (c : Bool) (j : ℤ) (y : A → ℤ) (p : Fin 3 → A → ℤ) :=
  ∀ e, |weighted c j (p 0 e) (p 1 e) (p 2 e) - y e| ≤ 346

theorem inside {c : Bool} {k : ℕ} (hk : k < count c) (e : Wire) :
    0 < mass c k e ∧ min (init c e) (mass c (count c) e) ≤ mass c k e ∧
    mass c k e ≤ max (init c e) (mass c (count c) e) := by
  have pos : ∀ c e, 0 < init c e ∧ 0 < mass c (count c) e := by decide +kernel
  have h := pos c e
  have le : (k:ℤ) ≤ count c := by omega
  have lo : 0 ≤ (k:ℤ) := by omega
  unfold mass at h ⊢
  rcases le_total 0 (step e) with hp | hn
  · have a := mul_nonneg lo hp
    have b := mul_le_mul_of_nonneg_right le hp
    omega
  have hb := mul_nonpos_of_nonneg_of_nonpos lo hn
  have ha := mul_le_mul_of_nonpos_right le hn
  omega

theorem balance (c : Bool) (k : ℕ) (z : Place) :
    div u v (mass c k) z = boundary (residual c + k + 1) 1 (residual c - 693 + k) 693 z := by
  have ha : ∀ c z, net (init c) z = boundary (residual c + 1) 1 (residual c - 693) 693 z := by
    decide +kernel
  have hb : ∀ z, net step z = boundary 1 0 1 0 z := by decide +kernel
  have ne : net (mass c k) z = net (init c) z + k * net step z := by
    simp only [net,mass,sum_add_distrib,← Finset.mul_sum]
    ring
  rw [net_eq,ne,ha,hb]
  unfold boundary
  split_ifs <;> ring

def options : Wire → List ℤ := ![
  [0,38,49,87],[0,38,49,87],[0,38,49,87],[0,38,49],[0,38,49],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[38,49,87,98],[0,38,49],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[38,49,87,98],[0,38,49],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[0,38,49,87],[49,87,98,136],[38,49,87,98],
  [0,38,49,87],[0,38,49],[0,38,49,87,98,136],[0,38,49],[0,38,49],[38,49,87,98],
  [0,38,49,87],[0,38,49,87,98,136],[38,49,87,98],[0,38,49,87],[0,38,49,87],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[0,38,49],[38,49,87,98],[0,38,49,87],
  [0,38,49],[0,38,49,87],[0,38,49],[0,38,49],[0,38,49,87],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[38,49,87,98],[0,38,49],[0,38,49],
  [38,49,87,98],[0,38,49,87],[0,38,49,87,98,136],[38,49,87,98],[0,38,49,87],[0,38,49],
  [0,38,49],[0,38,49],[0,38,49],[0,38,49],[0,38,49],[38,49,87,98],
  [0,38,49],[0,38,49,87],[0,38,49],[0,38,49],[0,38,49,87,98,136],[38,49,87,98],
  [0,38,49,87,98],[87,98,136]]

theorem projects {c : Bool} {j : ℤ} {k : ℕ} {f : Fin 3 → Wire → ℤ}
    (hj : mode c j) (hk : k < count c) (hb : bit f) (h : okLoad c j (mass c k) f)
    (e : Wire) : amount 0 f e ∈ options e := by
  let test (a b d : ℤ) (w : Wire) (t : Bool) (l : ℤ) :=
    min (init t w) (mass t (count t) w) ≤ weighted t l a b d + 346 ∧
    weighted t l a b d ≤ max (init t w) (mass t (count t) w) + 346
  have tab : ∀ (w : Wire) (a b d : Fin 2),
      (test a b d w true 346 ∨ test a b d w false 346 ∨ test a b d w false 335) →
      49*(a:ℤ) + 49*(b:ℤ) + 38*(d:ℤ) ∈ options w := by
    unfold test
    decide +kernel
  have he (i) : ∃ a : Fin 2, (a:ℤ) = f i e := by
    rcases hb i e with h|h
    · exact ⟨0,by rw [h];rfl⟩
    · exact ⟨1,by rw [h];rfl⟩
  obtain ⟨a,ha⟩ := he 0
  obtain ⟨b,hb⟩ := he 1
  obtain ⟨d,hd⟩ := he 2
  have ht : test a b d e c j := by
    unfold test
    rw [ha,hb,hd]
    have := inside hk e
    have he := abs_le.mp (h e)
    omega
  have sub := tab e a b d (by cases c <;> simp [mode] at hj <;> grind)
  rw [ha,hb,hd] at sub
  simpa +decide [amount,Fin.sum_univ_three,w] using sub

theorem noExit {c : Bool} {j : ℤ} {k : ℕ} {f : Fin 3 → Wire → ℤ}
    (hj : mode c j) (hk : k < count c) (hb : bit f) (h : okLoad c j (mass c k) f)
    (s : Starts f) : f 2 70 = 0 := by
  by_contra bad
  have used := (hb 2 70).resolve_left bad
  let z := amount 0 f
  have exit : z 70 = 38 ∧ z 73 = 98 ∧ z 26 = 0 ∧ z 31 = 0 ∧ z 56 = 0 := by
    have ha := output (internal s)
    have x : z 70 ∈ [38,87,136] := by
      simp only [z,amount,Fin.sum_univ_three,used]
      rcases hb 0 70 with h|h <;> rcases hb 1 70 with i|i <;> simp [w,h,i]
    have y : z 73 ∈ [87,98,136] := projects hj hk hb h 73
    have l := choices hb 26
    have m := choices hb 31
    have n := choices hb 56
    simp [z,values] at x y l m n ⊢
    omega
  have r := extract (internal s)
  have h0 : z 0 ∈ [0, 38, 49, 87] := projects hj hk hb h 0
  have h1 : z 1 ∈ [0, 38, 49, 87] := projects hj hk hb h 1
  have h2 : z 2 ∈ [0, 38, 49, 87] := projects hj hk hb h 2
  have h3 : z 3 ∈ [0, 38, 49] := projects hj hk hb h 3
  have h4 : z 4 ∈ [0, 38, 49] := projects hj hk hb h 4
  have h5 : z 5 ∈ [0, 38, 49] := projects hj hk hb h 5
  have h6 : z 6 ∈ [0, 38, 49] := projects hj hk hb h 6
  have h7 : z 7 ∈ [0, 38, 49] := projects hj hk hb h 7
  have h8 : z 8 ∈ [0, 38, 49] := projects hj hk hb h 8
  have h9 : z 9 ∈ [38, 49, 87, 98] := projects hj hk hb h 9
  have h10 : z 10 ∈ [0, 38, 49] := projects hj hk hb h 10
  have h11 : z 11 ∈ [0, 38, 49] := projects hj hk hb h 11
  have h12 : z 12 ∈ [0, 38, 49] := projects hj hk hb h 12
  have h13 : z 13 ∈ [0, 38, 49] := projects hj hk hb h 13
  have h14 : z 14 ∈ [0, 38, 49] := projects hj hk hb h 14
  have h15 : z 15 ∈ [38, 49, 87, 98] := projects hj hk hb h 15
  have h16 : z 16 ∈ [0, 38, 49] := projects hj hk hb h 16
  have h17 : z 17 ∈ [0, 38, 49] := projects hj hk hb h 17
  have h18 : z 18 ∈ [0, 38, 49] := projects hj hk hb h 18
  have h19 : z 19 ∈ [0, 38, 49] := projects hj hk hb h 19
  have h20 : z 20 ∈ [0, 38, 49] := projects hj hk hb h 20
  have h21 : z 21 ∈ [0, 38, 49, 87] := projects hj hk hb h 21
  have h22 : z 22 ∈ [49, 87, 98, 136] := projects hj hk hb h 22
  have h23 : z 23 ∈ [38, 49, 87, 98] := projects hj hk hb h 23
  have h24 : z 24 ∈ [0, 38, 49, 87] := projects hj hk hb h 24
  have h25 : z 25 ∈ [0, 38, 49] := projects hj hk hb h 25
  have h26 : z 26 ∈ [0] := by simp [exit]
  have h27 : z 27 ∈ [0, 38, 49] := projects hj hk hb h 27
  have h28 : z 28 ∈ [0, 38, 49] := projects hj hk hb h 28
  have h29 : z 29 ∈ [38, 49, 87, 98] := projects hj hk hb h 29
  have h30 : z 30 ∈ [0, 38, 49, 87] := projects hj hk hb h 30
  have h31 : z 31 ∈ [0] := by simp [exit]
  have h32 : z 32 ∈ [38, 49, 87, 98] := projects hj hk hb h 32
  have h33 : z 33 ∈ [0, 38, 49, 87] := projects hj hk hb h 33
  have h34 : z 34 ∈ [0, 38, 49, 87] := projects hj hk hb h 34
  have h35 : z 35 ∈ [0, 38, 49] := projects hj hk hb h 35
  have h36 : z 36 ∈ [0, 38, 49] := projects hj hk hb h 36
  have h37 : z 37 ∈ [0, 38, 49] := projects hj hk hb h 37
  have h38 : z 38 ∈ [0, 38, 49] := projects hj hk hb h 38
  have h39 : z 39 ∈ [0, 38, 49] := projects hj hk hb h 39
  have h40 : z 40 ∈ [38, 49, 87, 98] := projects hj hk hb h 40
  have h41 : z 41 ∈ [0, 38, 49, 87] := projects hj hk hb h 41
  have h42 : z 42 ∈ [0, 38, 49] := projects hj hk hb h 42
  have h43 : z 43 ∈ [0, 38, 49, 87] := projects hj hk hb h 43
  have h44 : z 44 ∈ [0, 38, 49] := projects hj hk hb h 44
  have h45 : z 45 ∈ [0, 38, 49] := projects hj hk hb h 45
  have h46 : z 46 ∈ [0, 38, 49, 87] := projects hj hk hb h 46
  have h47 : z 47 ∈ [0, 38, 49] := projects hj hk hb h 47
  have h48 : z 48 ∈ [0, 38, 49] := projects hj hk hb h 48
  have h49 : z 49 ∈ [0, 38, 49] := projects hj hk hb h 49
  have h50 : z 50 ∈ [0, 38, 49] := projects hj hk hb h 50
  have h51 : z 51 ∈ [38, 49, 87, 98] := projects hj hk hb h 51
  have h52 : z 52 ∈ [0, 38, 49] := projects hj hk hb h 52
  have h53 : z 53 ∈ [0, 38, 49] := projects hj hk hb h 53
  have h54 : z 54 ∈ [38, 49, 87, 98] := projects hj hk hb h 54
  have h55 : z 55 ∈ [0, 38, 49, 87] := projects hj hk hb h 55
  have h56 : z 56 ∈ [0] := by simp [exit]
  have h57 : z 57 ∈ [38, 49, 87, 98] := projects hj hk hb h 57
  have h58 : z 58 ∈ [0, 38, 49, 87] := projects hj hk hb h 58
  have h59 : z 59 ∈ [0, 38, 49] := projects hj hk hb h 59
  have h60 : z 60 ∈ [0, 38, 49] := projects hj hk hb h 60
  have h61 : z 61 ∈ [0, 38, 49] := projects hj hk hb h 61
  have h62 : z 62 ∈ [0, 38, 49] := projects hj hk hb h 62
  have h63 : z 63 ∈ [0, 38, 49] := projects hj hk hb h 63
  have h64 : z 64 ∈ [0, 38, 49] := projects hj hk hb h 64
  have h65 : z 65 ∈ [38, 49, 87, 98] := projects hj hk hb h 65
  have h66 : z 66 ∈ [0, 38, 49] := projects hj hk hb h 66
  have h67 : z 67 ∈ [0, 38, 49, 87] := projects hj hk hb h 67
  have h68 : z 68 ∈ [0, 38, 49] := projects hj hk hb h 68
  have h69 : z 69 ∈ [0, 38, 49] := projects hj hk hb h 69
  have h70 : z 70 ∈ [38] := by simp [exit]
  have h71 : z 71 ∈ [38, 49, 87, 98] := projects hj hk hb h 71
  have h72 : z 72 ∈ [0, 38, 49, 87, 98] := projects hj hk hb h 72
  have h73 : z 73 ∈ [98] := by simp [exit]
  have h74 : (z 19 + z 21) ∈ [0, 38, 49, 76, 87, 98, 125, 136] := by simp at h19 h21 ⊢; omega
  have h75 : (z 38 + z 46) ∈ [0, 38, 49, 76, 87, 98, 125, 136] := by simp at h38 h46 ⊢; omega
  have h23 : z 23 ∈ [38, 49] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
  have h25 : z 25 ∈ [38, 49] := midStep r.e15 h23 h25 h26 (by decide +kernel)
  have h29 : z 29 ∈ [38, 49, 87] := leftStep r.e18 h29 h30 h31 (by decide +kernel)
  have h30 : z 30 ∈ [38, 49, 87] := midStep r.e18 h29 h30 h31 (by decide +kernel)
  have h24 : z 24 ∈ [0, 38, 49] := midStep r.e19 h32 h24 h30 (by decide +kernel)
  have h75 : (z 38 + z 46) ∈ [0, 38, 49, 76, 87, 98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
  have h54 : z 54 ∈ [38, 49, 87] := leftStep r.e35 h54 h55 h56 (by decide +kernel)
  have h55 : z 55 ∈ [38, 49, 87] := midStep r.e35 h54 h55 h56 (by decide +kernel)
  have h68 : z 68 ∈ [38] := leftStep r.e44 h68 h69 h70 (by decide +kernel)
  have h69 : z 69 ∈ [0] := midStep r.e44 h68 h69 h70 (by decide +kernel)
  have h71 : z 71 ∈ [38, 49] := leftStep r.e45 h71 h63 h69 (by decide +kernel)
  have h63 : z 63 ∈ [38, 49] := midStep r.e45 h71 h63 h69 (by decide +kernel)
  have h71 : z 71 ∈ [49] := midStep r.e47 h73 h71 h72 (by decide +kernel)
  have h72 : z 72 ∈ [49] := rightStep r.e47 h73 h71 h72 (by decide +kernel)
  have h74 : (z 19 + z 21) ∈ [0, 38, 49, 87, 98, 136] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
  have h22 : z 22 ∈ [49, 87, 98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
  have h60 : z 60 ∈ [38, 49] := leftStep r.e39 h60 h62 h63 (by decide +kernel)
  have h62 : z 62 ∈ [0] := midStep r.e39 h60 h62 h63 (by decide +kernel)
  have h65 : z 65 ∈ [38, 49] := leftStep r.e41 h65 h62 h64 (by decide +kernel)
  have h64 : z 64 ∈ [38, 49] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
  have h67 : z 67 ∈ [0, 38, 49] := rightStep r.e42 h65 h66 h67 (by decide +kernel)
  have h53 : z 53 ∈ [0, 38] := midStep r.e43 h68 h53 h66 (by decide +kernel)
  have h66 : z 66 ∈ [0, 38] := rightStep r.e43 h68 h53 h66 (by decide +kernel)
  have h63 : z 63 ∈ [49] := midStep r.e45 h71 h63 h69 (by decide +kernel)
  have h59 : z 59 ∈ [0, 49] := midStep r.e46 h72 h59 h67 (by decide +kernel)
  have h67 : z 67 ∈ [0, 49] := rightStep r.e46 h72 h59 h67 (by decide +kernel)
  have h74 : (z 19 + z 21) ∈ [0, 38, 49, 87, 98] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
  have h51 : z 51 ∈ [38, 49, 87] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
  have h58 : z 58 ∈ [38, 49, 87] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
  have h60 : z 60 ∈ [49] := leftStep r.e39 h60 h62 h63 (by decide +kernel)
  have h58 : z 58 ∈ [49, 87] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
  have h61 : z 61 ∈ [0, 38] := rightStep r.e38 h58 h60 h61 (by decide +kernel)
  have h57 : z 57 ∈ [49, 87, 98] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
  rcases divide h53 with h53|h53
  · have h51 : z 51 ∈ [38, 49] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
    have h52 : z 52 ∈ [38, 49] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h66 : z 66 ∈ [38] := rightStep r.e43 h68 h53 h66 (by decide +kernel)
    have h65 : z 65 ∈ [38] := leftStep r.e42 h65 h66 h67 (by decide +kernel)
    have h67 : z 67 ∈ [0] := rightStep r.e42 h65 h66 h67 (by decide +kernel)
    have h59 : z 59 ∈ [49] := midStep r.e46 h72 h59 h67 (by decide +kernel)
    have h57 : z 57 ∈ [98] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h58 : z 58 ∈ [49] := midStep r.e37 h57 h58 h59 (by decide +kernel)
    have h61 : z 61 ∈ [0] := rightStep r.e38 h58 h60 h61 (by decide +kernel)
    have h50 : z 50 ∈ [38, 49] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h64 : z 64 ∈ [38] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
    have h47 : z 47 ∈ [38, 49] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h49 : z 49 ∈ [0] := midStep r.e31 h47 h49 h50 (by decide +kernel)
    have h44 : z 44 ∈ [38, 49] := midStep r.e32 h51 h44 h49 (by decide +kernel)
    have h45 : z 45 ∈ [49] := midStep r.e36 h57 h45 h55 (by decide +kernel)
    have h55 : z 55 ∈ [49] := rightStep r.e36 h57 h45 h55 (by decide +kernel)
    have h50 : z 50 ∈ [38] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h43 : z 43 ∈ [87] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h44 : z 44 ∈ [38] := midStep r.e27 h43 h44 h45 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [38, 49, 76, 87, 98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h47 : z 47 ∈ [38] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h51 : z 51 ∈ [38] := leftStep r.e32 h51 h44 h49 (by decide +kernel)
    have h52 : z 52 ∈ [38] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h54 : z 54 ∈ [38, 87] := leftStep r.e34 h54 h48 h52 (by decide +kernel)
    have h48 : z 48 ∈ [0, 49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    exact clash r.e35 h54 h55 h56 (by decide +kernel)
  · have h51 : z 51 ∈ [38, 87] := leftStep r.e33 h51 h52 h53 (by decide +kernel)
    have h52 : z 52 ∈ [0, 49] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h66 : z 66 ∈ [0] := rightStep r.e43 h68 h53 h66 (by decide +kernel)
    have h65 : z 65 ∈ [49] := leftStep r.e42 h65 h66 h67 (by decide +kernel)
    have h67 : z 67 ∈ [49] := rightStep r.e42 h65 h66 h67 (by decide +kernel)
    have h59 : z 59 ∈ [0] := midStep r.e46 h72 h59 h67 (by decide +kernel)
    have h57 : z 57 ∈ [49, 87] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h64 : z 64 ∈ [49] := rightStep r.e41 h65 h62 h64 (by decide +kernel)
    have h50 : z 50 ∈ [49] := midStep r.e40 h64 h50 h61 (by decide +kernel)
    have h61 : z 61 ∈ [0] := rightStep r.e40 h64 h50 h61 (by decide +kernel)
    have h47 : z 47 ∈ [49] := leftStep r.e31 h47 h49 h50 (by decide +kernel)
    have h49 : z 49 ∈ [0] := midStep r.e31 h47 h49 h50 (by decide +kernel)
    have h51 : z 51 ∈ [38] := leftStep r.e32 h51 h44 h49 (by decide +kernel)
    have h44 : z 44 ∈ [38] := midStep r.e32 h51 h44 h49 (by decide +kernel)
    have h52 : z 52 ∈ [0] := midStep r.e33 h51 h52 h53 (by decide +kernel)
    have h54 : z 54 ∈ [38, 49] := leftStep r.e34 h54 h48 h52 (by decide +kernel)
    have h48 : z 48 ∈ [38, 49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    have h55 : z 55 ∈ [38, 49] := midStep r.e35 h54 h55 h56 (by decide +kernel)
    have h58 : z 58 ∈ [49] := leftStep r.e38 h58 h60 h61 (by decide +kernel)
    have h43 : z 43 ∈ [38, 87] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h45 : z 45 ∈ [0, 49] := rightStep r.e27 h43 h44 h45 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [87, 98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h57 : z 57 ∈ [49] := leftStep r.e37 h57 h58 h59 (by decide +kernel)
    have h46 : z 46 ∈ [38, 49, 87] := rightStep r.e29 h75 h38 h46 (by decide +kernel)
    have h45 : z 45 ∈ [0] := midStep r.e36 h57 h45 h55 (by decide +kernel)
    have h55 : z 55 ∈ [49] := rightStep r.e36 h57 h45 h55 (by decide +kernel)
    have h43 : z 43 ∈ [38] := leftStep r.e27 h43 h44 h45 (by decide +kernel)
    have h54 : z 54 ∈ [49] := leftStep r.e35 h54 h55 h56 (by decide +kernel)
    have h28 : z 28 ∈ [0, 38] := midStep r.e26 h43 h28 h41 (by decide +kernel)
    have h41 : z 41 ∈ [0, 38] := rightStep r.e26 h43 h28 h41 (by decide +kernel)
    have h48 : z 48 ∈ [49] := midStep r.e34 h54 h48 h52 (by decide +kernel)
    have h40 : z 40 ∈ [38, 49, 87] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
    have h75 : (z 38 + z 46) ∈ [98] := leftStep r.e30 h75 h47 h48 (by decide +kernel)
    have h38 : z 38 ∈ [49] := midStep r.e29 h75 h38 h46 (by decide +kernel)
    have h46 : z 46 ∈ [49] := rightStep r.e29 h75 h38 h46 (by decide +kernel)
    have h35 : z 35 ∈ [49] := leftStep r.e22 h35 h37 h38 (by decide +kernel)
    have h37 : z 37 ∈ [0] := midStep r.e22 h35 h37 h38 (by decide +kernel)
    have h40 : z 40 ∈ [38, 49] := leftStep r.e24 h40 h37 h39 (by decide +kernel)
    have h39 : z 39 ∈ [38, 49] := rightStep r.e24 h40 h37 h39 (by decide +kernel)
    have h34 : z 34 ∈ [0, 49] := midStep r.e28 h46 h34 h42 (by decide +kernel)
    have h42 : z 42 ∈ [0, 49] := rightStep r.e28 h46 h34 h42 (by decide +kernel)
    have h33 : z 33 ∈ [49, 87] := leftStep r.e21 h33 h35 h36 (by decide +kernel)
    have h36 : z 36 ∈ [0, 38] := rightStep r.e21 h33 h35 h36 (by decide +kernel)
    have h32 : z 32 ∈ [49, 87, 98] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
    rcases divide h28 with h28|h28
    · have h27 : z 27 ∈ [38, 49] := midStep r.e16 h25 h27 h28 (by decide +kernel)
      have h2 : z 2 ∈ [0, 38, 49] := midStep r.e17 h29 h2 h27 (by decide +kernel)
      have h41 : z 41 ∈ [38] := rightStep r.e26 h43 h28 h41 (by decide +kernel)
      have h40 : z 40 ∈ [38] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
      have h42 : z 42 ∈ [0] := rightStep r.e25 h40 h41 h42 (by decide +kernel)
      have h34 : z 34 ∈ [49] := midStep r.e28 h46 h34 h42 (by decide +kernel)
      have h32 : z 32 ∈ [98] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
      have h33 : z 33 ∈ [49] := midStep r.e20 h32 h33 h34 (by decide +kernel)
      have h36 : z 36 ∈ [0] := rightStep r.e21 h33 h35 h36 (by decide +kernel)
      have h20 : z 20 ∈ [38, 49] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      have h39 : z 39 ∈ [38] := rightStep r.e24 h40 h37 h39 (by decide +kernel)
      have h18 : z 18 ∈ [38, 49] := leftStep r.e10 h18 h19 h20 (by decide +kernel)
      have h19 : z 19 ∈ [0] := midStep r.e10 h18 h19 h20 (by decide +kernel)
      have h24 : z 24 ∈ [49] := midStep r.e19 h32 h24 h30 (by decide +kernel)
      have h30 : z 30 ∈ [49] := rightStep r.e19 h32 h24 h30 (by decide +kernel)
      have h20 : z 20 ∈ [38] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [0, 38, 49, 87] := leftStep r.e13 h74 h19 h21 (by decide +kernel)
      have h18 : z 18 ∈ [38] := leftStep r.e10 h18 h19 h20 (by decide +kernel)
      have h22 : z 22 ∈ [87, 98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h29 : z 29 ∈ [49] := leftStep r.e18 h29 h30 h31 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [38, 49, 87] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
      have h11 : z 11 ∈ [0, 38] := midStep r.e9 h18 h11 h16 (by decide +kernel)
      have h16 : z 16 ∈ [0, 38] := rightStep r.e9 h18 h11 h16 (by decide +kernel)
      have h2 : z 2 ∈ [0] := midStep r.e17 h29 h2 h27 (by decide +kernel)
      have h27 : z 27 ∈ [49] := rightStep r.e17 h29 h2 h27 (by decide +kernel)
      have h21 : z 21 ∈ [38, 49, 87] := rightStep r.e13 h74 h19 h21 (by decide +kernel)
      have h9 : z 9 ∈ [38, 49, 87] := leftStep r.e4 h9 h10 h11 (by decide +kernel)
      have h15 : z 15 ∈ [38, 49, 87] := leftStep r.e8 h15 h16 h17 (by decide +kernel)
      have h25 : z 25 ∈ [49] := leftStep r.e16 h25 h27 h28 (by decide +kernel)
      have h23 : z 23 ∈ [49] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
      have h22 : z 22 ∈ [98] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h14 : z 14 ∈ [49] := midStep r.e12 h22 h14 h74 (by decide +kernel)
      have h74 : (z 19 + z 21) ∈ [49] := rightStep r.e12 h22 h14 h74 (by decide +kernel)
      have h12 : z 12 ∈ [49] := leftStep r.e6 h12 h13 h14 (by decide +kernel)
      have h13 : z 13 ∈ [0] := midStep r.e6 h12 h13 h14 (by decide +kernel)
      have h15 : z 15 ∈ [38, 49] := leftStep r.e7 h15 h8 h13 (by decide +kernel)
      have h8 : z 8 ∈ [38, 49] := midStep r.e7 h15 h8 h13 (by decide +kernel)
      have h21 : z 21 ∈ [49] := rightStep r.e13 h74 h19 h21 (by decide +kernel)
      have h5 : z 5 ∈ [38, 49] := leftStep r.e2 h5 h7 h8 (by decide +kernel)
      have h7 : z 7 ∈ [0] := midStep r.e2 h5 h7 h8 (by decide +kernel)
      have h9 : z 9 ∈ [38, 49] := leftStep r.e3 h9 h3 h7 (by decide +kernel)
      have h3 : z 3 ∈ [38, 49] := midStep r.e3 h9 h3 h7 (by decide +kernel)
      have h6 : z 6 ∈ [0, 49] := midStep r.e5 h12 h6 h10 (by decide +kernel)
      have h10 : z 10 ∈ [0, 49] := rightStep r.e5 h12 h6 h10 (by decide +kernel)
      have h4 : z 4 ∈ [0, 49] := midStep r.e11 h21 h4 h17 (by decide +kernel)
      have h17 : z 17 ∈ [0, 49] := rightStep r.e11 h21 h4 h17 (by decide +kernel)
      have h0 : z 0 ∈ [38, 49, 87] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
      have h1 : z 1 ∈ [38, 49, 87] := leftStep r.e1 h1 h5 h6 (by decide +kernel)
      rcases divide h3 with h3|h3
      · have h0 : z 0 ∈ [38, 87] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
        have h9 : z 9 ∈ [38] := leftStep r.e3 h9 h3 h7 (by decide +kernel)
        have h10 : z 10 ∈ [0] := midStep r.e4 h9 h10 h11 (by decide +kernel)
        have h11 : z 11 ∈ [38] := rightStep r.e4 h9 h10 h11 (by decide +kernel)
        have h6 : z 6 ∈ [49] := midStep r.e5 h12 h6 h10 (by decide +kernel)
        have h16 : z 16 ∈ [0] := rightStep r.e9 h18 h11 h16 (by decide +kernel)
        have h1 : z 1 ∈ [87] := leftStep r.e1 h1 h5 h6 (by decide +kernel)
        have h5 : z 5 ∈ [38] := midStep r.e1 h1 h5 h6 (by decide +kernel)
        have h8 : z 8 ∈ [38] := rightStep r.e2 h5 h7 h8 (by decide +kernel)
        have h15 : z 15 ∈ [38] := leftStep r.e7 h15 h8 h13 (by decide +kernel)
        exact clash r.e8 h15 h16 h17 (by decide +kernel)
      · have h0 : z 0 ∈ [49] := leftStep r.e0 h0 h3 h4 (by decide +kernel)
        have h4 : z 4 ∈ [0] := rightStep r.e0 h0 h3 h4 (by decide +kernel)
        have h9 : z 9 ∈ [49] := leftStep r.e3 h9 h3 h7 (by decide +kernel)
        have h10 : z 10 ∈ [49] := midStep r.e4 h9 h10 h11 (by decide +kernel)
        have h11 : z 11 ∈ [0] := rightStep r.e4 h9 h10 h11 (by decide +kernel)
        have h6 : z 6 ∈ [0] := midStep r.e5 h12 h6 h10 (by decide +kernel)
        have h16 : z 16 ∈ [38] := rightStep r.e9 h18 h11 h16 (by decide +kernel)
        have h17 : z 17 ∈ [49] := rightStep r.e11 h21 h4 h17 (by decide +kernel)
        have h1 : z 1 ∈ [38, 49] := leftStep r.e1 h1 h5 h6 (by decide +kernel)
        exact clash r.e8 h15 h16 h17 (by decide +kernel)
    · have h25 : z 25 ∈ [38] := leftStep r.e16 h25 h27 h28 (by decide +kernel)
      have h27 : z 27 ∈ [0] := midStep r.e16 h25 h27 h28 (by decide +kernel)
      have h2 : z 2 ∈ [38, 49, 87] := midStep r.e17 h29 h2 h27 (by decide +kernel)
      have h41 : z 41 ∈ [0] := rightStep r.e26 h43 h28 h41 (by decide +kernel)
      have h23 : z 23 ∈ [38] := leftStep r.e15 h23 h25 h26 (by decide +kernel)
      have h40 : z 40 ∈ [49] := leftStep r.e25 h40 h41 h42 (by decide +kernel)
      have h42 : z 42 ∈ [49] := rightStep r.e25 h40 h41 h42 (by decide +kernel)
      have h34 : z 34 ∈ [0] := midStep r.e28 h46 h34 h42 (by decide +kernel)
      have h22 : z 22 ∈ [87] := leftStep r.e14 h22 h23 h24 (by decide +kernel)
      have h24 : z 24 ∈ [49] := rightStep r.e14 h22 h23 h24 (by decide +kernel)
      have h32 : z 32 ∈ [87, 98] := leftStep r.e19 h32 h24 h30 (by decide +kernel)
      have h30 : z 30 ∈ [38, 49] := rightStep r.e19 h32 h24 h30 (by decide +kernel)
      have h32 : z 32 ∈ [87] := leftStep r.e20 h32 h33 h34 (by decide +kernel)
      have h33 : z 33 ∈ [87] := midStep r.e20 h32 h33 h34 (by decide +kernel)
      have h36 : z 36 ∈ [38] := rightStep r.e21 h33 h35 h36 (by decide +kernel)
      have h39 : z 39 ∈ [38] := leftStep r.e23 h39 h20 h36 (by decide +kernel)
      have h20 : z 20 ∈ [0] := midStep r.e23 h39 h20 h36 (by decide +kernel)
      exact clash r.e24 h40 h37 h39 (by decide +kernel)

section Chains
set_option maxHeartbeats 300000

-- A new chain on the same topology as Toll.Circuit.next. Only the
-- incidence lemmas are reused. The input and forbidden weights differ.

variable {V A : Type} [Fintype A] [DecidableEq V] {C : Circuit V A}
  {c : Bool} {k : ℕ}

structure Valid (C : Circuit V A) (c : Bool) (k : ℕ) : Prop where
  ranked : IsRankedDAG C.tail C.head
  sep : C.src ≠ C.early ∧ C.src ≠ C.last ∧ C.early ≠ C.last
  stop : ∀ a, C.tail a ≠ C.early
  endEq : ∀ y : A → ℤ, div C.tail C.head y C.last = -y C.final
  positive : ∀ e, 0 < C.ref e
  input : ∀ v, div C.tail C.head C.ref v = C.netAt (residual c + k) k (residual c) v
  rejects : ∀ j, mode c j → ∀ p, bit p →
    (∀ i v, div C.tail C.head (p i) v = endpointBalance C.src (C.goal i) 1 v) →
    okLoad c j C.ref p → False

theorem Valid.final (ok : Valid C c k) : C.ref C.final = residual c := by
  have h := ok.input C.last
  rw [ok.endEq] at h
  simp [netAt,ok.sep.2.1.symm,ok.sep.2.2.symm] at h
  omega

theorem Valid.early (ok : Valid C c k) (y : A → ℤ) (hy : ∀ a, 0 ≤ y a) :
    div C.tail C.head y C.early ≤ 0 := by
  unfold div
  have h : univ.filter (fun a => C.tail a = C.early) = ∅ := by ext; simp [ok.stop]
  rw [h,sum_empty,zero_sub]
  exact neg_nonpos.mpr (sum_nonneg (fun e _ => hy e))

theorem Valid.total [Fintype V] (_ok : Valid C c k) {a b r : ℤ} {y : A → ℤ}
    (h : ∀ v, div C.tail C.head y v = C.netAt a b r v) : a = b+r := by
  have hs := sum_div_eq_zero C.tail C.head y
  simp_rw [h,netAt] at hs
  simp [sum_sub_distrib] at hs
  omega

def emptyChain (c : Bool) : Circuit (Fin 3) Unit :=
  ⟨0,1,2,fun _ => 0,fun _ => 2,fun _ => residual c,()⟩

theorem start (c : Bool) : Valid (emptyChain c) c 0 := by
  refine ⟨⟨Fin.val,fun e => by change (0:ℕ)<2; decide⟩,by simp +decide [emptyChain],
    by simp +decide [emptyChain],?_,?_,?_,?_⟩
  · intro y
    simp +decide [div,emptyChain]
  · intro e;cases c <;> simp [emptyChain,residual]
  · intro v
    fin_cases v <;> simp +decide [div,emptyChain,netAt]
  intro j hj p hb hs hw
  specialize hs 2 1
  simp +decide [div,emptyChain,goal,endpointBalance] at hs

def add (C : Circuit V A) (c : Bool) (k : ℕ) : Circuit (Place ⊕ V) (Bigger A) :=
  { C.next 0 0 with ref := fun
      | .inl e => mass c k e
      | .inr (.inl e) => C.ref e
      | .inr (.inr i) => ![1,residual c - 693 + k,693] i }

theorem input (ok : Valid C c k) (z : Place ⊕ V) :
    div (add C c k).tail (add C c k).head (add C c k).ref z =
      (add C c k).netAt (residual c + (↑(k+1:ℕ):ℤ)) (k+1) (residual c) z := by
  change div (C.next 0 0).tail (C.next 0 0).head (add C c k).ref z = _
  cases z with
  | inl z =>
    rw [left]
    change div u v (mass c k) z + _ + _ + _ = _
    rw [balance]
    simp [add,next,link,netAt,boundary]
    split_ifs <;> omega
  | inr z =>
    rw [right]
    change div C.tail C.head C.ref z - _ - _ = _
    rw [ok.input]
    simp [add,next,link,netAt]
    split_ifs <;> omega

theorem extend (ok : Valid C c k) (hk : k < count c) :
    Valid (add C c k) c (k+1) := by
  refine ⟨?_,by simp [add,next,ok.sep.2.2],?_,?_,?_,input ok,?_⟩
  · obtain ⟨r,h⟩ := ok.ranked
    refine ⟨Sum.elim Fin.val (fun w => 50+r w),?_⟩
    rintro (a|a|i)
    · exact (by decide +kernel : ∀ e, (u e).val < (v e).val) a
    · exact Nat.add_lt_add_left (h a) _
    change (exits i).val < 50 + _
    exact lt_of_lt_of_le (exits i).isLt (Nat.le_add_right _ _)
  · rintro (e|e|i)
    · simp [add,next]
    · simpa [add,next] using ok.stop e
    simp [add,next]
  · intro y
    change div (C.next 0 0).tail (C.next 0 0).head y (.inr C.last) = _
    rw [right,ok.endEq,if_neg ok.sep.2.2.symm,if_neg ok.sep.2.1.symm]
    simp [add,next]
  · rintro (e|e|i)
    · exact (inside hk e).1
    · exact ok.positive e
    fin_cases i <;> cases c <;> simp [add,residual] <;> omega
  intro j hj p hb hp h
  have cross : Crosses C 0 0 p := by
    intro i z
    have s := hp i z
    simpa only [goal,add] using s
  refine ok.rejects j hj (back p) (fun i e => hb i (rest e)) ?_ (fun e => h (rest e))
  intro i z
  have hz : p i (link 0) = 0 := by
    by_cases hi : i = 2
    · subst i
      have s : Starts (front p) := by
        intro i z hz
        have nz : ∀ z : Place, z.val < 47 → z ≠ 47 ∧ z ≠ 48 ∧ z ≠ 49 := by decide
        obtain ⟨a,b,c⟩ := nz z hz
        simp [front_eq cross,boundary,a,b,c]
      have h0 := noExit (f:=front p) hj hk (fun i e => hb i (localArc e))
        (fun e => h (localArc e)) s
      have l := front_eq cross 2 47
      rw [net_eq,net,show atNode 47 = (∅,{70}) by decide] at l
      simp +decide [boundary,h0] at l
      omega
    have hn (e) : 0 ≤ back p i e := by
      rcases hb i (rest e) with hl|hl <;> simp [back,hl]
    have ne := ok.early _ hn
    rw [later_eq cross] at ne
    simp [goal,hi,ok.sep.2.2,ok.sep.1.symm] at ne
    rcases hb i (link 0) with h|h <;> omega
  have hs := front_sum cross i
  have h1 : p i (link 1) + p i (link 2) = 1 := by omega
  rw [later_eq cross,hz,h1]
  simp [endpointBalance,sub_eq_add_neg,add_comm]

-- A common feasible traversal for both chains. Each path leaves via U.
def forward (C : Circuit V A) (c : Bool) (p : Fin 3 → A → ℤ) : Prop :=
  bit p ∧ (∀ i v, div C.tail C.head (p i) v = endpointBalance C.src C.last 1 v) ∧
  ∀ e, |weighted c 346 (p 0 e) (p 1 e) (p 2 e) - C.ref e| < 346

theorem thru (hk : k < count c) (e : Wire) :
    |weighted c 346 (Toll.witness 0 e) (Toll.witness 1 e) (Toll.witness 2 e) - mass c k e| < 346 := by
  have t : ∀ c e, let a := weighted c 346 (Toll.witness 0 e) (Toll.witness 1 e) (Toll.witness 2 e)
                  |a - init c e| < 346 ∧ |a - mass c (count c) e| < 346 := by decide +kernel
  obtain ⟨a,b⟩ := t c e
  rw [abs_lt] at a b ⊢
  have := inside hk e
  omega

theorem forward_next {p : Fin 3 → A → ℤ} (h : forward C c p) (hk : k < count c) :
    forward (add C c k) c (Circuit.extend p) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rintro (a|a|l)
    · exact bits i a
    · exact h.1 i a
    simp [Circuit.extend]; tauto
  · intro i z
    change div (C.next 0 0).tail (C.next 0 0).head _ z = _
    cases z with
    | inl z =>
      rw [left]
      change div u v (witness i) z + _ + _ + _ = _
      rw [witness_flow]
      simp +decide [Circuit.extend,add,next,endpointBalance]
    | inr z =>
      rw [right]
      change div C.tail C.head (p i) z - _ - _ = _
      rw [h.2.1]
      simp +decide [Circuit.extend,add,next,endpointBalance]
  rintro (e|e|l)
  · exact thru hk e
  · exact h.2.2 e
  fin_cases l <;> cases c <;>
    simp +decide [weighted,Circuit.extend,add,residual,abs_lt,count] at hk ⊢ <;> omega

theorem base_walk (c : Bool) : forward (emptyChain c) c (fun _ _ => 1) := by
  refine ⟨fun _ _ => Or.inr rfl,?_,?_⟩
  · intro i v
    fin_cases v <;> simp +decide [div,emptyChain,endpointBalance]
  intro e
  cases c <;> simp [weighted,emptyChain,residual]

theorem chain (c : Bool) (m : ℕ) (le : m ≤ count c) :
    ∃ (V A : Type) (_fv : Fintype V) (_fa : Fintype A) (_ev : DecidableEq V) (_ea : DecidableEq A),
      ∃ C : Circuit V A, Valid C c m ∧ ∃ p, forward C c p := by
  induction m with
  | zero => exact ⟨Fin 3,Unit,inferInstance,inferInstance,inferInstance,inferInstance,_,start c,_,base_walk c⟩
  | succ k ih =>
    obtain ⟨V,A,fv,fa,ev,ea,C,ok,p,h⟩ := ih (by omega)
    letI := fv
    letI := fa
    letI := ev
    letI := ea
    exact ⟨Place ⊕ V,Bigger A,inferInstance,inferInstance,inferInstance,inferInstance,_,
      extend ok le,_,forward_next h le⟩

end Chains

section Graph
-- Same fork and ports as Four. The numerical constraints and the
-- excluded triples on both sides are established again here.
open Four (Node Arc leftArc rightArc gate aux source target distinct off order
  left_net right_net aux_net macroNet Routes g l r bits left_balance right_balance
  earlyP earlyQ junctions)

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)

def d : Fin 4 → ℤ := ![346,346,269,335]
noncomputable def demand (i : Fin 4) : ℝ := d i

def gateMass : Fin 11 → ℤ := ![949,347,602,207,949,50,346,346,257,129,128]
def ref : Arc A B → ℤ
  | .inl a => P.ref a
  | .inr (.inl a) => Q.ref a
  | .inr (.inr i) => gateMass i

noncomputable def x (a : Arc A B) : ℝ := ref P Q a

variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : Valid P false 140) (good : Valid Q true 207)

include ok good in
theorem ranked [Fintype V] [Fintype W] : IsRankedDAG (Four.tail P Q) (Four.head P Q) := by
  obtain ⟨r,hr⟩ := ok.ranked
  obtain ⟨s,hs⟩ := good.ranked
  let a := univ.sup r
  let b := univ.sup s
  have lr (z) : r z ≤ a := le_sup (mem_univ z)
  have ls (z) : s z ≤ b := le_sup (mem_univ z)
  refine ⟨order P Q r s a b,?_⟩
  rintro (e|e|i)
  · simp [order,Four.tail,Four.head,ok.stop]
    have := hr e
    have := lr (P.tail e)
    split <;> omega
  · simp [order,Four.tail,Four.head,good.stop]
    have := hs e
    have := ls (Q.tail e)
    split <;> omega
  have := lr P.last
  have := ls Q.last
  fin_cases i <;> simp [Four.tail,Four.head,aux,order,ok.sep.1,good.sep.1,ok.sep.2.2.symm,
    good.sep.2.2.symm] <;> omega

set_option maxHeartbeats 1000000

include ok good in
theorem supply (z : Node V W) :
    div (Four.tail P Q) (Four.head P Q) (ref P Q) z = intMultiflowBalance source (target P Q) d z := by
  rcases z with z|z|z
  · rw [left_net]
    change div P.tail P.head P.ref z + _ - _ - _ = _
    rw [ok.input]
    simp [residual,netAt,ref,gateMass,intMultiflowBalance,Fin.sum_univ_succ,d,
      endpointBalance,target,source,aux]
    split_ifs <;> omega
  · rw [right_net]
    change div Q.tail Q.head Q.ref z + _ - _ - _ = _
    rw [good.input]
    simp [residual,netAt,ref,gateMass,intMultiflowBalance,Fin.sum_univ_succ,d,
      endpointBalance,target,source,aux]
    split_ifs <;> omega
  rw [aux_net]
  fin_cases z <;> simp +decide [intMultiflowBalance,endpointBalance,Fin.sum_univ_succ,d,
    source,target,macroNet,aux,ref,gateMass]

include ok good in
theorem positive (a) : 0 < ref P Q a := by
  rcases a with a|a|a
  · exact ok.positive a
  · exact good.positive a
  exact (by decide : ∀ i, 0 < gateMass i) a

include ok good in
theorem equation : C1.EquationOne (Four.tail P Q) (Four.head P Q) source (target P Q) demand (x P Q) := by
  rw [C1.equationOne_iff (distinct P Q) (off P Q)]
  refine ⟨fun a => (Int.cast_pos.mpr (positive P Q ok good a)).le,?_⟩
  intro z
  have h := congrArg (Int.cast : ℤ → ℝ) (supply P Q ok good z)
  simpa [div,x,demand,intMultiflowBalance,multiflowBalance,endpointBalance,
    realEndpointBalance] using h

theorem maximum : C1.largest demand = 346 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i _ => ?_)
    fin_cases i <;> norm_num [demand,d]
  rw [show (346:ℝ) = demand 0 by norm_num [demand,d]]
  exact Finset.le_sup' demand (Finset.mem_univ _)

variable {P Q} [DecidableEq A] [DecidableEq B]
def val (z : Fin 4 → ℤ) := 346 * z 0 + 346 * z 1 + 269 * z 2 + 335 * z 3
def load (p : Routes P Q) (e) := val (fun i => (p i).flow e)
def Fine (p : Routes P Q) := ∀ e, |load p e - ref P Q e| ≤ 346

variable (p : Routes P Q)
omit [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B] in
theorem cast_load (e) : routingLoad (Four.tail P Q) (Four.head P Q) demand p e = load p e := by
  simp [load,val,routingLoad,demand,d,Fin.sum_univ_succ,add_assoc]


variable [Fintype V] [Fintype W]
omit [Fintype W] in
include ok in
theorem throughP (i : Fin 4) :
    g p i 0 = earlyP p i + l p i P.final ∧ 0 ≤ earlyP p i := by
  have h := ok.total (left_balance p i)
  have h1 := left_balance p i P.last
  rw [ok.endEq] at h1
  simp [netAt,ok.sep.2.1.symm,ok.sep.2.2.symm] at h1
  have h2 := ok.early (l p i) (fun e => (p i).flow_nonneg _)
  rw [left_balance] at h2
  simp [netAt,ok.sep.1.symm,ok.sep.2.2] at h2
  unfold earlyP
  constructor <;> omega

omit [Fintype V] in
include good in
theorem throughQ (i : Fin 4) :
    g p i 4 = earlyQ p i + (g p i 5 + g p i 6 + g p i 7) ∧ 0 ≤ earlyQ p i := by
  have h := good.total (right_balance p i)
  have h2 := good.early (r p i) (fun e => (p i).flow_nonneg _)
  rw [right_balance] at h2
  simp [netAt,good.sep.1.symm,good.sep.2.2] at h2
  unfold earlyQ
  constructor <;> omega

omit [Fintype W] in
include ok in
theorem left_unit (i : Fin 4) :
    ∀ z, div P.tail P.head (l p i) z =
      P.netAt (g p i 0) (earlyP p i) (g p i 0 - earlyP p i) z := by
  have h := ok.total (left_balance p i)
  intro z
  rw [left_balance,show g p i 2 + g p i 3 = g p i 0 - earlyP p i by unfold earlyP; omega]
  rfl

omit [Fintype V] in
include good in
theorem right_unit (i : Fin 4) :
    ∀ z, div Q.tail Q.head (r p i) z =
      Q.netAt (g p i 4) (earlyQ p i) (g p i 4 - earlyQ p i) z := by
  have h := good.total (right_balance p i)
  intro z
  rw [right_balance,show g p i 5 + g p i 6 + g p i 7 = g p i 4 - earlyQ p i by unfold earlyQ; omega]
  rfl

omit [Fintype W] in
include ok in
theorem unusedP (i : Fin 4) (h0 : g p i 0 = 0) : ∀ e, l p i e = 0 := by
  have h1 := throughP ok p i
  have hn : 0 ≤ l p i P.final := (p i).flow_nonneg _
  have he : earlyP p i = 0 := by omega
  have h := nonnegative_zero_div_eq_zero P.tail P.head (flow:=l p i) ok.ranked
    (fun _ => (p i).flow_nonneg _) (by
      intro z; rw [left_unit ok p i z,h0,he]; simp [netAt])
  exact fun e => congrFun h e

omit [Fintype V] in
include good in
theorem unusedQ (i : Fin 4) (h0 : g p i 4 = 0) : ∀ e, r p i e = 0 := by
  have h1 := throughQ good p i
  have ha := bits p i 5
  have hb := bits p i 6
  have hc := bits p i 7
  have he : earlyQ p i = 0 := by omega
  have h := nonnegative_zero_div_eq_zero Q.tail Q.head (flow:=r p i) good.ranked
    (fun _ => (p i).flow_nonneg _) (by
      intro z; rw [right_unit good p i z,h0,he]; simp [netAt])
  exact fun e => congrFun h e


variable {p : Routes P Q}
omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [Fintype A] [Fintype B] in
theorem gate_error (h : Fine p) (a : Fin 11) :
    |val (fun i => g p i a) - gateMass a| ≤ 346 := h (gate a)

omit [Fintype W] in
include ok in
theorem otherP (i : Fin 4) (hi : i ≠ 2) :
    earlyP p i = 0 ∧ l p i P.final = g p i 0 := by
  obtain ⟨a,b⟩ := throughP ok p i
  have h := bits p i 9
  simp [earlyP,hi] at b
  have he : earlyP p i = 0 := by simp [earlyP,hi]; omega
  exact ⟨he,by omega⟩

omit [Fintype V] in
include good in
theorem otherQ (i : Fin 4) (hi : i ≠ 3) : earlyQ p i = 0 := by
  have b := (throughQ good p i).2
  have h := bits p i 10
  simp [earlyQ,hi] at b ⊢
  omega

omit [Fintype W] in
include ok in
theorem groupP (h : Fine p) (hl : g p 2 9 = 0) :
    g p 2 0 = 1 ∧
    ((g p 0 0 = 1 ∧ g p 1 0 = 1 ∧ g p 3 0 = 0) ∨
     (g p 0 0 = 1 ∧ g p 1 0 = 0 ∧ g p 3 0 = 1) ∨
     (g p 0 0 = 0 ∧ g p 1 0 = 1 ∧ g p 3 0 = 1)) := by
  have h0 := throughP ok p 2
  have hl0 : earlyP p 2 = 1 := by simp [earlyP,hl]
  have e0 := bits p 2 0
  have h1 : 0 ≤ l p 2 P.final := (p 2).flow_nonneg _
  have h2 : g p 2 0 = 1 := by omega
  have h3 : l p 2 P.final = 0 := by omega
  have hh : |val (fun i => l p i P.final) - P.ref P.final| ≤ 346 := h (leftArc P.final)
  rw [ok.final,val,abs_le] at hh
  simp [residual] at hh
  have ha := (otherP (p:=p) ok 0 (by decide)).2
  have hb := (otherP (p:=p) ok 1 (by decide)).2
  have hc := (otherP (p:=p) ok 3 (by decide)).2
  have ja := (junctions p 0).1
  have jb := (junctions p 1).1
  have jc := (junctions p 3).1
  have jl := (junctions p 2).1
  have t := gate_error h 1
  rw [show gateMass 1 = 347 by decide,val,abs_le] at t
  have ea := bits p 0 0
  have eb := bits p 1 0
  have ec := bits p 3 0
  refine ⟨h2,?_⟩
  omega

omit [Fintype V] in
include good in
theorem groupQ (h : Fine p) (hl : g p 3 10 = 0) :
    g p 0 4 = 1 ∧ g p 1 4 = 1 ∧ g p 2 4 = 0 ∧ g p 3 4 = 1 := by
  have eq (i : Fin 4) : g p i 4 =
      earlyQ p i + (g p i 5 + (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)) := by
    obtain ⟨_,_,ha,hb⟩ := junctions p i
    rw [(throughQ good p i).1,ha,hb]
  have force (i : Fin 4) (hi : earlyQ p i + (if i = 0 then 1 else 0) +
      (if i = 1 then 1 else 0) = 1) : g p i 4 = 1 := by
    have := eq i
    have a := bits p i 4
    have b := bits p i 5
    omega
  have a := force 0 (by rw [otherQ good 0 (by decide)]; decide)
  have b := force 1 (by rw [otherQ good 1 (by decide)]; decide)
  have c := force 3 (by simp +decide [earlyQ,hl])
  have t := gate_error h 4
  rw [show gateMass 4 = 949 by decide,val,abs_le] at t
  have e := bits p 2 4
  exact ⟨a,b,by omega,c⟩

omit [Fintype V] [Fintype W] in
theorem overload (h : Fine p) (hl : g p 2 9 = 1) (hb : g p 3 10 = 1) : False := by
  have a := (junctions p 2).2.1
  have b := (junctions p 3).2.1
  have c := bits p 0 8
  have d := bits p 1 8
  have e := bits p 2 10
  have f := bits p 3 9
  have t := gate_error h 8
  rw [show gateMass 8 = 257 by decide,val,abs_le] at t
  omega

end Graph

section Gap
open Four (Node Arc leftArc rightArc gate aux source target distinct off order
  left_net right_net aux_net macroNet Routes g l r bits left_balance right_balance
  earlyP earlyQ junctions)

variable {V W A B : Type} (P : Circuit V A) (Q : Circuit W B)
variable [DecidableEq V] [DecidableEq W] [Fintype A] [Fintype B]
  (ok : Valid P false 140) (good : Valid Q true 207)
variable [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B] {P Q}
variable {p : Routes P Q}

omit [Fintype W] in
include ok in
theorem noP (h : Fine p) (hl : g p 2 9 = 0) (hs : g p 2 0 = 1)
    (a b : Fin 4) (na : a ≠ 2) (nb : b ≠ 2)
    (ha : g p a 0 = 1) (hb : g p b 0 = 1)
    (j : ℤ) (hj : mode false j)
    (eq : ∀ e, 346*l p a e + j*l p b e + 269*l p 2 e = load p (leftArc e)) : False := by
  let f := ![l p a,l p b,l p 2]
  apply ok.rejects j hj f
  · intro i e
    fin_cases i
    · exact (p a).flow_eq_zero_or_one _
    · exact (p b).flow_eq_zero_or_one _
    exact (p 2).flow_eq_zero_or_one _
  · have e1 := (otherP (p:=p) ok a na).1
    have e2 := (otherP (p:=p) ok b nb).1
    have e3 : earlyP p 2 = 1 := by simp [earlyP,hl]
    intro i z
    fin_cases i <;> simp +decide [f,left_unit ok,ha,hb,hs,e1,e2,e3,netAt,goal,endpointBalance]
  intro e
  have t : |load p (leftArc e) - P.ref e| ≤ 346 := h (leftArc e)
  rw [← eq] at t
  simpa +decide [weighted,f] using t

omit [Fintype W] in
include ok in
theorem needP (h : Fine p) : g p 2 9 = 1 := by
  by_contra bad
  have hl := (bits p 2 9).resolve_right bad
  obtain ⟨hs,hc⟩ := groupP ok h hl
  have err (e) : load p (leftArc e) =
      346*l p 0 e + 346*l p 1 e + 269*l p 2 e + 335*l p 3 e := rfl
  rcases hc with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · apply noP ok h hl hs 0 1 (by decide) (by decide) a b 346 (by simp [mode])
    intro e
    rw [err,unusedP ok p 3 c]
    omega
  · apply noP ok h hl hs 0 3 (by decide) (by decide) a c 335 (by simp [mode])
    intro e
    rw [err,unusedP ok p 1 b]
    omega
  apply noP ok h hl hs 1 3 (by decide) (by decide) b c 335 (by simp [mode])
  intro e
  rw [err,unusedP ok p 0 a]
  omega

omit [Fintype V] in
include good in
theorem needQ (h : Fine p) : g p 3 10 = 1 := by
  by_contra bad
  have hl := (bits p 3 10).resolve_right bad
  obtain ⟨ha,hb,hc,hd⟩ := groupQ good h hl
  let f := ![r p 0,r p 1,r p 3]
  apply good.rejects 346 (by simp [mode]) f
  · intro i e
    fin_cases i
    · exact (p 0).flow_eq_zero_or_one _
    · exact (p 1).flow_eq_zero_or_one _
    exact (p 3).flow_eq_zero_or_one _
  · have e1 := otherQ (p:=p) good 0 (by decide)
    have e2 := otherQ (p:=p) good 1 (by decide)
    have e3 : earlyQ p 3 = 1 := by simp [earlyQ,hl]
    intro i z
    fin_cases i <;> simp +decide [f,right_unit good,ha,hb,hd,e1,e2,e3,netAt,goal,endpointBalance]
  intro e
  have t : |346*r p 0 e + 346*r p 1 e + 269*r p 2 e + 335*r p 3 e - Q.ref e| ≤ 346 :=
    h (rightArc e)
  rw [unusedQ good p 2 hc] at t
  simpa +decide [weighted,f] using t

include ok good in
theorem impossible (h : Fine p) : False := overload h (needP ok h) (needQ good h)

variable (p : Routes P Q)
open C1

include ok good in
theorem gap : ∃ a, 347 ≤ |routingLoad (Four.tail P Q) (Four.head P Q) demand p a - x P Q a| := by
  by_contra! h
  apply impossible ok good (p:=p)
  intro e
  have h1 := h e
  rw [x,cast_load] at h1
  have h2 : |load p e - ref P Q e| < 347 := by exact_mod_cast h1
  omega

include ok good in
theorem failure : Fails (Four.tail P Q) (Four.head P Q) source (target P Q) demand (x P Q) := by
  intro r
  obtain ⟨a,ha⟩ := gap ok good r
  refine ⟨a,?_⟩
  rw [maximum]
  by_contra! bad
  have le : |routingLoad (Four.tail P Q) (Four.head P Q) demand r a - x P Q a| ≤ 346 :=
    abs_le.mpr ⟨by linarith [bad.1],by linarith [bad.2]⟩
  linarith

-- Matching upper bound with only one exceptional arc.
section Attain
variable (P Q)
def plans : Fin 4 → List (Fin 11) := ![[0,2,4,6],[0,2,4,7],[0,3,8,9],[1,4,5,8,10]]
def selected (i : Fin 4) (a : Fin 11) : ℤ := if a ∈ plans i then 1 else 0

variable (p : Fin 3 → A → ℤ) (q : Fin 3 → B → ℤ)
def chosen (i : Fin 4) : Arc A B → ℤ
  | .inl a => ![p 0 a,p 1 a,p 2 a,0] i
  | .inr (.inl a) => ![q 0 a,q 1 a,0,q 2 a] i
  | .inr (.inr a) => selected i a

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B]
  [Fintype A] [Fintype B] in
theorem nonnegative (bp : bit p) (bq : bit q) (i) (a) : 0 ≤ chosen p q i a := by
  have a1 (i e) : 0 ≤ p i e := by rcases bp i e with h|h <;> omega
  have a2 (i e) : 0 ≤ q i e := by rcases bq i e with h|h <;> omega
  rcases a with a|a|a
  · fin_cases i <;> simp [chosen,a1]
  · fin_cases i <;> simp [chosen,a2]
  exact (by decide : ∀ i a, 0 ≤ selected i a) i a

set_option maxHeartbeats 1200000

omit [Fintype V] [Fintype W] [DecidableEq A] [DecidableEq B] in
theorem realization
    (hp : forward P false p) (hq : ∀ i z, div Q.tail Q.head (q i) z = endpointBalance Q.src Q.last 1 z)
    (i : Fin 4) (z : Node V W) :
    div (Four.tail P Q) (Four.head P Q) (chosen p q i) z = endpointBalance source (target P Q i) 1 z := by
  rcases z with z|z|z
  · rw [left_net]
    have zero : div P.tail P.head (fun _ => (0:ℤ)) z = 0 := by simp [div]
    fin_cases i <;>
      simp +decide [chosen,hp.2.1,zero,target,selected,endpointBalance,source,aux]
  · rw [right_net]
    have zero : div Q.tail Q.head (fun _ => (0:ℤ)) z = 0 := by simp [div]
    fin_cases i <;>
      simp +decide [chosen,hq,zero,target,selected,endpointBalance,source,aux]
  rw [aux_net]
  fin_cases i <;> fin_cases z <;>
    simp +decide [macroNet,chosen,selected,target,source,endpointBalance,aux]

include ok good in
theorem to_paths (hp : forward P false p) (bq : bit q)
    (hq : ∀ i z, div Q.tail Q.head (q i) z = endpointBalance Q.src Q.last 1 z) :
    ∃ t : Routes P Q, ∀ i a, (t i).flow a = chosen p q i a := by
  have each (i : Fin 4) : ∃ t : DirectedPath (Four.tail P Q) (Four.head P Q) source (target P Q i),
      ∀ a, t.flow a = chosen p q i a := by
    have hi : IntegralMultiflow (Four.tail P Q) (Four.head P Q) source (fun _ : Fin 1 => target P Q i)
        (fun _ => 1) (chosen p q i) := by
      refine ⟨nonnegative p q hp.1 bq i,fun z => ?_⟩
      simpa [intMultiflowBalance,Fin.sum_univ_one] using realization P Q p q hp hq i z
    obtain ⟨r,hr⟩ := K3.Eight.units (ranked P Q ok good) (fun _ => off P Q i) hi
    exact ⟨r 0,fun a => by simpa only [Fin.sum_univ_one] using (hr a).symm⟩
  choose t ht using each
  exact ⟨t,ht⟩

include ok good in
theorem attain (hp : forward P false p) (hq : forward Q true q) :
    ∃ t : Routes P Q, load t (gate 8) - ref P Q (gate 8) = 347 ∧
      ∀ a, a ≠ gate 8 → |load t a - ref P Q a| < 346 := by
  obtain ⟨t,ht⟩ := to_paths P Q ok good p q hp hq.1 hq.2.1
  refine ⟨t,?_,?_⟩
  · unfold load
    simp_rw [ht]
    change val (fun i => selected i 8) - gateMass 8 = 347
    decide +kernel
  rintro (a|a|a) ne
  · change |load t (leftArc a) - P.ref a| < 346
    simpa +decide [weighted,load,val,ht,chosen,leftArc] using hp.2.2 a
  · change |load t (rightArc a) - Q.ref a| < 346
    simpa +decide [weighted,load,val,ht,chosen,rightArc] using hq.2.2 a
  have test : ∀ b, b ≠ 8 → |val (fun i => selected i b) - gateMass b| < 346 := by decide +kernel
  change |load t (gate a) - gateMass a| < 346
  unfold load
  simp_rw [ht]
  exact test a (fun e => ne (congrArg gate e))

end Attain

theorem witness :
    ∃ (V A : Type) (_fv : Fintype V) (fa : Fintype A) (ev : DecidableEq V)
      (ea : DecidableEq A) (t h : A → V) (s : V) (z : Fin 4 → V) (y : A → ℝ),
      letI := fa
      letI := ev
      letI := ea
      Acyclic t h ∧ Function.Injective z ∧ (∀ i, z i ≠ s) ∧
      (∀ i, 0 < demand i) ∧ (∀ e, 0 < y e) ∧ largest demand = 346 ∧
      EquationOne t h s z demand y ∧ Fails t h s z demand y ∧
      (∀ p : Routing t h s z, ∃ e, 347 ≤ |routingLoad t h demand p e - y e|) ∧
      ∃ p : Routing t h s z, ∃ a, routingLoad t h demand p a - y a = 347 ∧
        ∀ e, e ≠ a → |routingLoad t h demand p e - y e| < 346 := by
  obtain ⟨V,A,fv,fa,ev,ea,P,ok,f,hf⟩ := chain false 140 (by decide)
  obtain ⟨W,B,fw,fb,ew,eb,Q,good,g,hg⟩ := chain true 207 (by decide)
  obtain ⟨t,te,ta⟩ := attain P Q ok good f g hf hg
  refine ⟨Node V W,Arc A B,inferInstance,inferInstance,inferInstance,inferInstance,
    Four.tail P Q,Four.head P Q,source,target P Q,x P Q,
    (ranked_iff_acyclic _ _).mp (ranked P Q ok good),distinct P Q,off P Q,
    by intro i; fin_cases i <;> norm_num [demand,d],
    fun a => Int.cast_pos.mpr (positive P Q ok good a),maximum,
    equation P Q ok good,failure ok good,gap ok good,t,gate 8,?_,?_⟩
  · rw [cast_load,x]
    exact_mod_cast te
  intro a ne
  rw [cast_load,x]
  exact_mod_cast ta a ne

#print axioms witness

end Gap
end Msverify.Sharper
