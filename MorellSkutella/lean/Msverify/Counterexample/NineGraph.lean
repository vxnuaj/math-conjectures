/- The two three-part graphs. Arc numbers are local to a part. -/
import Msverify.Counterexample.Threshold

namespace Msverify.Nine

inductive Case
  | nine | ten
  deriving DecidableEq, Fintype

inductive Joint
  | m6 | a5 | a7 | a4 | m8 | m5 | m9 | m10 | a8 | m12 | m17 | a9 | a11 | a12 | m13 | m14 | a14 | a13 | m18 | m15 | m16 | a15
  deriving DecidableEq, Fintype

inductive Elbow
  | tm6 | ta5 | ta3 | ta4 | tm5 | tm7 | tm8 | tm10 | ta6 | tm11 | ta7 | tm12 | ta9
  deriving DecidableEq, Fintype

inductive Letter
  | A | B | C
  deriving DecidableEq, Fintype

inductive Pair
  | U | V
  deriving DecidableEq, Fintype

inductive Link
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16 | e17 | e18 | e19 | e20 | e21 | e22 | e23 | e24 | e25 | e26 | e27 | e28 | e29 | e30 | e31 | e32 | e33 | e34 | e35
  deriving DecidableEq, Fintype

inductive Spur
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f9 | f10 | f11 | f12 | f13 | f14 | f15 | f16 | f17 | f18 | f19 | f20 | f21
  deriving DecidableEq, Fintype

open Case Joint Elbow Letter Pair Link Spur

def count : Case → ℕ
  | nine => 2
  | ten => 3

def extra : Case → ℕ
  | nine => 1
  | ten => 0

abbrev Index (r : Case) := (Fin (count r) × Letter) ⊕ (Fin (extra r) × Pair) ⊕ Unit
abbrev Arc (r : Case) := (Fin (count r) × Link) ⊕ (Fin (extra r) × Spur)

inductive Node (r : Case)
  | source
  | large (i : Fin (count r)) (j : Joint)
  | little (i : Fin (extra r)) (j : Elbow)
  | sink (i : Index r)
  deriving DecidableEq, Fintype

open Node
variable {r : Case}

abbrev link (i : Fin (count r)) (e : Link) : Arc r := .inl (i,e)
abbrev spur (i : Fin (extra r)) (e : Spur) : Arc r := .inr (i,e)
abbrev major (i : Fin (count r)) (j : Letter) : Index r := .inl (i,j)
abbrev minor (i : Fin (extra r)) (j : Pair) : Index r := .inr (.inl (i,j))
abbrev center : Index r := .inr (.inr ())

def tail : Arc r → Node r
  | .inl (i,e0) => large i m6
  | .inl (i,e1) => large i a5
  | .inl (i,e2) => large i a7
  | .inl (i,e3) => large i a4
  | .inl (i,e4) => large i m8
  | .inl (i,e5) => large i m5
  | .inl (i,e6) => large i m9
  | .inl (i,e7) => large i m5
  | .inl (i,e8) => large i m6
  | .inl (i,e9) => large i m10
  | .inl (i,e10) => large i a8
  | .inl (i,e11) => large i m12
  | .inl (i,e12) => large i m17
  | .inl (i,e13) => large i m8
  | .inl (i,e14) => large i a9
  | .inl (i,e15) => large i m10
  | .inl (i,e16) => large i m9
  | .inl (i,e17) => large i a11
  | .inl (i,e18) => large i a12
  | .inl (i,e19) => large i m13
  | .inl (i,e20) => large i m14
  | .inl (i,e21) => large i a14
  | .inl (i,e22) => large i m12
  | .inl (i,e23) => large i a13
  | .inl (i,e24) => large i m18
  | .inl (i,e25) => large i m13
  | .inl (i,e26) => large i m15
  | .inl (i,e27) => large i m16
  | .inl (i,e28) => large i m14
  | .inl (i,e29) => large i a15
  | .inl (_,e30) => source
  | .inl (i,e31) => large i m15
  | .inl (i,e32) => large i m16
  | .inl (i,e33) => large i m17
  | .inl (i,e34) => large i m18
  | .inl (_,e35) => source
  | .inr (i,f0) => little i tm6
  | .inr (i,f1) => little i ta5
  | .inr (i,f2) => little i ta3
  | .inr (i,f3) => little i ta4
  | .inr (i,f4) => little i tm5
  | .inr (i,f5) => little i tm7
  | .inr (i,f6) => little i tm8
  | .inr (i,f7) => little i tm10
  | .inr (i,f8) => little i tm5
  | .inr (i,f9) => little i ta6
  | .inr (i,f10) => little i tm11
  | .inr (i,f11) => little i tm6
  | .inr (i,f12) => little i ta7
  | .inr (i,f13) => little i tm12
  | .inr (i,f14) => little i tm7
  | .inr (i,f15) => little i tm8
  | .inr (i,f16) => little i ta9
  | .inr (i,f17) => little i tm10
  | .inr (i,f18) => little i tm11
  | .inr (_,f19) => source
  | .inr (i,f20) => little i tm12
  | .inr (_,f21) => source

def head : Arc r → Node r
  | .inl (_,e0) => sink center
  | .inl (i,e1) => sink (major i A)
  | .inl (i,e2) => sink (major i B)
  | .inl (i,e3) => sink (major i C)
  | .inl (i,e4) => large i a4
  | .inl (i,e5) => large i a4
  | .inl (i,e6) => large i a5
  | .inl (i,e7) => large i a5
  | .inl (i,e8) => large i m5
  | .inl (i,e9) => large i m6
  | .inl (i,e10) => large i a7
  | .inl (i,e11) => large i a7
  | .inl (i,e12) => large i a8
  | .inl (i,e13) => large i a8
  | .inl (i,e14) => large i m8
  | .inl (i,e15) => large i a9
  | .inl (i,e16) => large i a9
  | .inl (i,e17) => large i m9
  | .inl (i,e18) => large i m10
  | .inl (i,e19) => large i a11
  | .inl (i,e20) => large i a11
  | .inl (i,e21) => large i a12
  | .inl (i,e22) => large i a12
  | .inl (i,e23) => large i m12
  | .inl (i,e24) => large i a13
  | .inl (i,e25) => large i a13
  | .inl (i,e26) => large i m13
  | .inl (i,e27) => large i a14
  | .inl (i,e28) => large i a14
  | .inl (i,e29) => large i m14
  | .inl (i,e30) => large i a15
  | .inl (i,e31) => large i a15
  | .inl (i,e32) => large i m15
  | .inl (i,e33) => large i m16
  | .inl (i,e34) => large i m17
  | .inl (i,e35) => large i m18
  | .inr (_,f0) => sink center
  | .inr (i,f1) => sink (minor i U)
  | .inr (i,f2) => sink (minor i V)
  | .inr (i,f3) => little i ta3
  | .inr (i,f4) => little i ta3
  | .inr (i,f5) => little i ta4
  | .inr (i,f6) => little i ta4
  | .inr (i,f7) => little i ta5
  | .inr (i,f8) => little i ta5
  | .inr (i,f9) => little i tm5
  | .inr (i,f10) => little i ta6
  | .inr (i,f11) => little i ta6
  | .inr (i,f12) => little i tm6
  | .inr (i,f13) => little i ta7
  | .inr (i,f14) => little i ta7
  | .inr (i,f15) => little i tm7
  | .inr (i,f16) => little i tm8
  | .inr (i,f17) => little i ta9
  | .inr (i,f18) => little i ta9
  | .inr (i,f19) => little i tm10
  | .inr (i,f20) => little i tm11
  | .inr (i,f21) => little i tm12

def rank : Node r → ℕ
  | source => 0
  | large _ m6 => 10
  | large _ a5 => 12
  | large _ a7 => 13
  | large _ a4 => 12
  | large _ m8 => 11
  | large _ m5 => 11
  | large _ m9 => 8
  | large _ m10 => 9
  | large _ a8 => 12
  | large _ m12 => 7
  | large _ m17 => 2
  | large _ a9 => 10
  | large _ a11 => 7
  | large _ a12 => 8
  | large _ m13 => 5
  | large _ m14 => 6
  | large _ a14 => 7
  | large _ a13 => 6
  | large _ m18 => 1
  | large _ m15 => 4
  | large _ m16 => 3
  | large _ a15 => 5
  | little _ tm6 => 7
  | little _ ta5 => 10
  | little _ ta3 => 10
  | little _ ta4 => 6
  | little _ tm5 => 9
  | little _ tm7 => 5
  | little _ tm8 => 4
  | little _ tm10 => 1
  | little _ ta6 => 8
  | little _ tm11 => 2
  | little _ ta7 => 6
  | little _ tm12 => 1
  | little _ ta9 => 3
  | sink _ => 30

theorem dag (r : Case) : IsRankedDAG (tail (r:=r)) head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,k⟩|⟨i,k⟩) <;> cases k <;> simp [rank,tail,head]

def high : Case → ℝ
  | nine => 47
  | ten => 27

def low : Case → ℝ
  | nine => 35
  | ten => 20

def demand : Index r → ℝ
  | .inl (_,C) => low r
  | .inr (.inl (_,V)) => 36
  | _ => high r

def longMass (r : Case) : Link → ℝ
  | e0 => match r with | nine => 19 | ten => 9
  | e1 => match r with | nine => 47 | ten => 27
  | e2 => match r with | nine => 47 | ten => 27
  | e3 => match r with | nine => 35 | ten => 20
  | e4 => match r with | nine => 22 | ten => 12
  | e5 => match r with | nine => 13 | ten => 8
  | e6 => match r with | nine => 12 | ten => 7
  | e7 => match r with | nine => 35 | ten => 20
  | e8 => match r with | nine => 48 | ten => 28
  | e9 => match r with | nine => 67 | ten => 37
  | e10 => match r with | nine => 36 | ten => 21
  | e11 => match r with | nine => 11 | ten => 6
  | e12 => match r with | nine => 10 | ten => 5
  | e13 => match r with | nine => 26 | ten => 16
  | e14 => match r with | nine => 48 | ten => 28
  | e15 => match r with | nine => 14 | ten => 9
  | e16 => match r with | nine => 34 | ten => 19
  | e17 => match r with | nine => 46 | ten => 26
  | e18 => match r with | nine => 81 | ten => 46
  | e19 => match r with | nine => 23 | ten => 13
  | e20 => match r with | nine => 23 | ten => 13
  | e21 => match r with | nine => 46 | ten => 26
  | e22 => match r with | nine => 35 | ten => 20
  | e23 => match r with | nine => 46 | ten => 26
  | e24 => match r with | nine => 35 | ten => 20
  | e25 => match r with | nine => 11 | ten => 6
  | e26 => match r with | nine => 34 | ten => 19
  | e27 => match r with | nine => 35 | ten => 20
  | e28 => match r with | nine => 11 | ten => 6
  | e29 => match r with | nine => 34 | ten => 19
  | e30 => match r with | nine => 20 | ten => 10
  | e31 => match r with | nine => 14 | ten => 9
  | e32 => match r with | nine => 48 | ten => 28
  | e33 => match r with | nine => 83 | ten => 48
  | e34 => match r with | nine => 93 | ten => 53
  | e35 => match r with | nine => 128 | ten => 73

def shortMass : Spur → ℝ
  | f0 => 9
  | f1 => 47
  | f2 => 36
  | f3 => 24
  | f4 => 12
  | f5 => 1
  | f6 => 23
  | f7 => 11
  | f8 => 36
  | f9 => 48
  | f10 => 22
  | f11 => 26
  | f12 => 35
  | f13 => 11
  | f14 => 24
  | f15 => 25
  | f16 => 48
  | f17 => 35
  | f18 => 13
  | f19 => 46
  | f20 => 35
  | f21 => 46

def x : Arc r → ℝ
  | .inl (_,e) => longMass r e
  | .inr (_,e) => shortMass e

theorem positive (e : Arc r) : 0 < x e := by
  rcases e with ⟨_,j⟩|⟨_,j⟩
  · cases r <;> cases j <;> norm_num [x,longMass]
  · cases j <;> norm_num [x,shortMass]

theorem bounds (i : Index r) : low r ≤ demand i ∧ demand i ≤ high r := by
  rcases i with ⟨_,j⟩|⟨i,j⟩|_
  · cases j <;> cases r <;> norm_num [low,high,demand]
  · cases r
    · cases j <;> norm_num [low,high,demand]
    · exact Fin.elim0 i
  · cases r <;> norm_num [low,high,demand]

set_option maxHeartbeats 1800000 in
theorem letter_sum {M : Type*} [AddCommMonoid M] (f : Letter → M) :
    ∑ u, f u = f A + (f B + (f C)) := by
  rw [show (Finset.univ : Finset Letter) = {A,B,C} by decide]
  simp

set_option maxHeartbeats 1800000 in
theorem pair_sum {M : Type*} [AddCommMonoid M] (f : Pair → M) :
    ∑ u, f u = f U + (f V) := by
  rw [show (Finset.univ : Finset Pair) = {U,V} by decide]
  simp

set_option maxHeartbeats 1800000 in
theorem link_sum {M : Type*} [AddCommMonoid M] (f : Link → M) :
    ∑ u, f u = f e0 + (f e1 + (f e2 + (f e3 + (f e4 + (f e5 + (f e6 + (f e7 + (f e8 + (f e9 + (f e10 + (f e11 + (f e12 + (f e13 + (f e14 + (f e15 + (f e16 + (f e17 + (f e18 + (f e19 + (f e20 + (f e21 + (f e22 + (f e23 + (f e24 + (f e25 + (f e26 + (f e27 + (f e28 + (f e29 + (f e30 + (f e31 + (f e32 + (f e33 + (f e34 + (f e35))))))))))))))))))))))))))))))))))) := by
  rw [show (Finset.univ : Finset Link) = {e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35} by decide]
  simp

set_option maxHeartbeats 1800000 in
theorem spur_sum {M : Type*} [AddCommMonoid M] (f : Spur → M) :
    ∑ u, f u = f f0 + (f f1 + (f f2 + (f f3 + (f f4 + (f f5 + (f f6 + (f f7 + (f f8 + (f f9 + (f f10 + (f f11 + (f f12 + (f f13 + (f f14 + (f f15 + (f f16 + (f f17 + (f f18 + (f f19 + (f f20 + (f f21))))))))))))))))))))) := by
  rw [show (Finset.univ : Finset Spur) = {f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21} by decide]
  simp

def incidence (y : Arc r → ℝ) : Node r → ℝ
  | source => (∑ i, (y (link i e30) + y (link i e35))) + (∑ i, (y (spur i f19) + y (spur i f21)))
  | large i m6 => y (link i e0) + y (link i e8) - (y (link i e9))
  | large i a5 => y (link i e1) - (y (link i e6) + y (link i e7))
  | large i a7 => y (link i e2) - (y (link i e10) + y (link i e11))
  | large i a4 => y (link i e3) - (y (link i e4) + y (link i e5))
  | large i m8 => y (link i e4) + y (link i e13) - (y (link i e14))
  | large i m5 => y (link i e5) + y (link i e7) - (y (link i e8))
  | large i m9 => y (link i e6) + y (link i e16) - (y (link i e17))
  | large i m10 => y (link i e9) + y (link i e15) - (y (link i e18))
  | large i a8 => y (link i e10) - (y (link i e12) + y (link i e13))
  | large i m12 => y (link i e11) + y (link i e22) - (y (link i e23))
  | large i m17 => y (link i e12) + y (link i e33) - (y (link i e34))
  | large i a9 => y (link i e14) - (y (link i e15) + y (link i e16))
  | large i a11 => y (link i e17) - (y (link i e19) + y (link i e20))
  | large i a12 => y (link i e18) - (y (link i e21) + y (link i e22))
  | large i m13 => y (link i e19) + y (link i e25) - (y (link i e26))
  | large i m14 => y (link i e20) + y (link i e28) - (y (link i e29))
  | large i a14 => y (link i e21) - (y (link i e27) + y (link i e28))
  | large i a13 => y (link i e23) - (y (link i e24) + y (link i e25))
  | large i m18 => y (link i e24) + y (link i e34) - (y (link i e35))
  | large i m15 => y (link i e26) + y (link i e31) - (y (link i e32))
  | large i m16 => y (link i e27) + y (link i e32) - (y (link i e33))
  | large i a15 => y (link i e29) - (y (link i e30) + y (link i e31))
  | little i tm6 => y (spur i f0) + y (spur i f11) - (y (spur i f12))
  | little i ta5 => y (spur i f1) - (y (spur i f7) + y (spur i f8))
  | little i ta3 => y (spur i f2) - (y (spur i f3) + y (spur i f4))
  | little i ta4 => y (spur i f3) - (y (spur i f5) + y (spur i f6))
  | little i tm5 => y (spur i f4) + y (spur i f8) - (y (spur i f9))
  | little i tm7 => y (spur i f5) + y (spur i f14) - (y (spur i f15))
  | little i tm8 => y (spur i f6) + y (spur i f15) - (y (spur i f16))
  | little i tm10 => y (spur i f7) + y (spur i f17) - (y (spur i f19))
  | little i ta6 => y (spur i f9) - (y (spur i f10) + y (spur i f11))
  | little i tm11 => y (spur i f10) + y (spur i f18) - (y (spur i f20))
  | little i ta7 => y (spur i f12) - (y (spur i f13) + y (spur i f14))
  | little i tm12 => y (spur i f13) + y (spur i f20) - (y (spur i f21))
  | little i ta9 => y (spur i f16) - (y (spur i f17) + y (spur i f18))
  | sink (.inl (i,A)) => -y (link i e1)
  | sink (.inl (i,B)) => -y (link i e2)
  | sink (.inl (i,C)) => -y (link i e3)
  | sink (.inr (.inl (i,U))) => -y (spur i f1)
  | sink (.inr (.inl (i,V))) => -y (spur i f2)
  | sink (.inr (.inr _)) => -((∑ i, y (link i e0)) + (∑ i, y (spur i f0)))

set_option maxHeartbeats 12000000 in
theorem divergence (y : Arc r → ℝ) (w : Node r) :
    div tail head y w = incidence y w := by
  rcases w with _|⟨i,j⟩|⟨i,j⟩|(⟨i,j⟩|⟨i,j⟩|z)
  all_goals try cases j
  all_goals try cases z
  all_goals simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    link_sum,spur_sum,tail,head,link,spur,major,minor,center,incidence,
    Finset.sum_add_distrib]

end Msverify.Nine
