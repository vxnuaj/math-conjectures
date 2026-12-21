/- The eleven-destination graph. See Eleven.md for the arc numbers. -/
import Msverify.Counterexample.TwelveBound

namespace Msverify.Eleven

open Twelve (House Place Step step_sum house_sum)

inductive Joint
  | m6 | m4 | a5 | a4 | m7 | m5 | m8 | a6 | m9 | a7 | m12 | a8 | m11 | a12 | a11 | m15 | m13 | a14 | a13 | m16 | m14 | a15 | m17 | m18 | a16
  deriving DecidableEq, Fintype

inductive Letter
  | A | B | C | D
  deriving DecidableEq, Fintype

inductive Link
  | e0 | e1 | e2 | e3 | e4 | e5 | e6 | e7 | e8 | e9 | e10 | e11 | e12 | e13 | e14 | e15 | e16 | e17 | e18 | e19 | e20 | e21 | e22 | e23 | e24 | e25 | e26 | e27 | e28 | e29 | e30 | e31 | e32 | e33 | e34 | e35 | e36 | e37 | e38 | e39 | e40
  deriving DecidableEq, Fintype

abbrev Index := (Bool × House) ⊕ Letter ⊕ Unit

inductive Node
  | source
  | small (i : Bool) (j : Place)
  | joint (u : Joint)
  | sink (j : Index)
  deriving DecidableEq, Fintype

abbrev Arc := (Bool × Step) ⊕ Link

abbrev side (i : Bool) (e : Step) : Arc := .inl (i,e)
abbrev link (e : Link) : Arc := .inr e

abbrev privateSink (i : Bool) (j : House) : Index := .inl (i,j)
abbrev big (j : Letter) : Index := .inr (.inl j)
abbrev center : Index := .inr (.inr ())

open Node Twelve.House Twelve.Place Twelve.Step Letter Link Joint

def tail : Arc → Node
  | .inl (_,sJ) => source
  | .inl (_,sV) => source
  | .inl (i,VA) => small i V
  | .inl (i,VU) => small i V
  | .inl (i,UH) => small i U
  | .inl (i,UT) => small i U
  | .inl (i,TD) => small i T
  | .inl (i,TR) => small i T
  | .inl (i,RJ) => small i R
  | .inl (i,RP) => small i R
  | .inl (i,PA) => small i P
  | .inl (i,PC) => small i P
  | .inl (i,JQ) => small i J
  | .inl (i,QC) => small i Q
  | .inl (i,QD) => small i Q
  | .inr e0 => joint m6
  | .inr e1 => joint m4
  | .inr e2 => joint a5
  | .inr e3 => joint a4
  | .inr e4 => joint m7
  | .inr e5 => joint m4
  | .inr e6 => joint m5
  | .inr e7 => joint m8
  | .inr e8 => joint m5
  | .inr e9 => joint a6
  | .inr e10 => joint m9
  | .inr e11 => joint m6
  | .inr e12 => joint a7
  | .inr e13 => joint m12
  | .inr e14 => joint m7
  | .inr e15 => joint a8
  | .inr e16 => joint m9
  | .inr e17 => joint m8
  | .inr e18 => joint m11
  | .inr e19 => joint a12
  | .inr e20 => joint a11
  | .inr e21 => joint m15
  | .inr e22 => joint m11
  | .inr e23 => joint m13
  | .inr e24 => joint a14
  | .inr e25 => joint m12
  | .inr e26 => joint a13
  | .inr e27 => joint m16
  | .inr e28 => joint m13
  | .inr e29 => joint m14
  | .inr e30 => joint a15
  | .inr e31 => joint m14
  | .inr e32 => joint m17
  | .inr e33 => joint m18
  | .inr e34 => joint m15
  | .inr e35 => joint a16
  | .inr e36 => joint m17
  | .inr e37 => joint m16
  | .inr e38 => source
  | .inr e39 => joint m18
  | .inr e40 => source

def head : Arc → Node
  | .inl (i,sJ) => small i J
  | .inl (i,sV) => small i V
  | .inl (i,VA) => sink (privateSink i a)
  | .inl (i,VU) => small i U
  | .inl (_,UH) => sink center
  | .inl (i,UT) => small i T
  | .inl (i,TD) => sink (privateSink i d)
  | .inl (i,TR) => small i R
  | .inl (i,RJ) => small i J
  | .inl (i,RP) => small i P
  | .inl (i,PA) => sink (privateSink i a)
  | .inl (i,PC) => sink (privateSink i c)
  | .inl (i,JQ) => small i Q
  | .inl (i,QC) => sink (privateSink i c)
  | .inl (i,QD) => sink (privateSink i d)
  | .inr e0 => sink center
  | .inr e1 => sink (big A)
  | .inr e2 => sink (big B)
  | .inr e3 => sink (big C)
  | .inr e4 => joint a4
  | .inr e5 => joint a4
  | .inr e6 => joint m4
  | .inr e7 => joint a5
  | .inr e8 => joint a5
  | .inr e9 => joint m5
  | .inr e10 => joint a6
  | .inr e11 => joint a6
  | .inr e12 => joint m6
  | .inr e13 => joint a7
  | .inr e14 => joint a7
  | .inr e15 => joint m7
  | .inr e16 => joint a8
  | .inr e17 => joint a8
  | .inr e18 => joint m8
  | .inr e19 => joint m9
  | .inr e20 => sink (big D)
  | .inr e21 => joint a11
  | .inr e22 => joint a11
  | .inr e23 => joint m11
  | .inr e24 => joint a12
  | .inr e25 => joint a12
  | .inr e26 => joint m12
  | .inr e27 => joint a13
  | .inr e28 => joint a13
  | .inr e29 => joint m13
  | .inr e30 => joint a14
  | .inr e31 => joint a14
  | .inr e32 => joint m14
  | .inr e33 => joint a15
  | .inr e34 => joint a15
  | .inr e35 => joint m15
  | .inr e36 => joint a16
  | .inr e37 => joint a16
  | .inr e38 => joint m16
  | .inr e39 => joint m17
  | .inr e40 => joint m18

def rank : Node → ℕ
  | source => 0
  | small _ V => 1
  | small _ U => 2
  | small _ T => 3
  | small _ R => 4
  | small _ J | small _ P => 5
  | small _ Q => 6
  | joint m6 => 12
  | joint m4 => 15
  | joint a5 => 15
  | joint a4 => 16
  | joint m7 => 10
  | joint m5 => 14
  | joint m8 => 6
  | joint a6 => 13
  | joint m9 => 8
  | joint a7 => 11
  | joint m12 => 6
  | joint a8 => 9
  | joint m11 => 5
  | joint a12 => 7
  | joint a11 => 6
  | joint m15 => 4
  | joint m13 => 4
  | joint a14 => 6
  | joint a13 => 5
  | joint m16 => 1
  | joint m14 => 3
  | joint a15 => 5
  | joint m17 => 2
  | joint m18 => 1
  | joint a16 => 3
  | sink _ => 30

theorem dag : IsRankedDAG tail head := by
  refine ⟨rank,?_⟩
  rintro (⟨i,k⟩|u)
  · cases k <;> simp [rank,tail,head]
  · cases u <;> simp [rank,tail,head]

def demand : Index → ℝ
  | .inl (_,c) => 92
  | .inr (.inl C) => 110
  | .inr (.inl D) => 84
  | _ => 137

def x : Arc → ℝ
  | .inl (_,sJ) => 44
  | .inl (_,sV) => 365
  | .inl (_,VA) => 92
  | .inl (_,VU) => 273
  | .inl (_,UH) => 43
  | .inl (_,UT) => 230
  | .inl (_,TD) => 92
  | .inl (_,TR) => 138
  | .inl (_,RJ) => 47
  | .inl (_,RP) => 91
  | .inl (_,PA) => 45
  | .inl (_,PC) => 46
  | .inl (_,JQ) => 91
  | .inl (_,QC) => 46
  | .inl (_,QD) => 45
  | .inr e0 => 51
  | .inr e1 => 137
  | .inr e2 => 137
  | .inr e3 => 110
  | .inr e4 => 82
  | .inr e5 => 28
  | .inr e6 => 165
  | .inr e7 => 27
  | .inr e8 => 110
  | .inr e9 => 275
  | .inr e10 => 217
  | .inr e11 => 58
  | .inr e12 => 109
  | .inr e13 => 53
  | .inr e14 => 56
  | .inr e15 => 138
  | .inr e16 => 29
  | .inr e17 => 109
  | .inr e18 => 136
  | .inr e19 => 246
  | .inr e20 => 84
  | .inr e21 => 55
  | .inr e22 => 29
  | .inr e23 => 165
  | .inr e24 => 163
  | .inr e25 => 83
  | .inr e26 => 136
  | .inr e27 => 53
  | .inr e28 => 83
  | .inr e29 => 248
  | .inr e30 => 136
  | .inr e31 => 27
  | .inr e32 => 275
  | .inr e33 => 53
  | .inr e34 => 83
  | .inr e35 => 138
  | .inr e36 => 55
  | .inr e37 => 83
  | .inr e38 => 136
  | .inr e39 => 330
  | .inr e40 => 383

theorem demand_bounds (i : Index) : 83 ≤ demand i ∧ demand i ≤ 137 := by
  rcases i with ⟨_,j⟩|j|_ <;> (try cases j) <;> norm_num [demand]

theorem positive (e : Arc) : 0 < x e := by
  rcases e with ⟨i,k⟩|u
  · cases k <;> norm_num [x]
  · cases u <;> norm_num [x]

set_option maxHeartbeats 1600000 in
theorem letter_sum {M : Type*} [AddCommMonoid M] (f : Letter → M) :
    ∑ u, f u = f A + (f B + (f C + (f D))) := by
  rw [show (Finset.univ : Finset Letter) = {A,B,C,D} by decide]
  simp

set_option maxHeartbeats 1600000 in
theorem link_sum {M : Type*} [AddCommMonoid M] (f : Link → M) :
    ∑ u, f u = f e0 + (f e1 + (f e2 + (f e3 + (f e4 + (f e5 + (f e6 + (f e7 + (f e8 + (f e9 + (f e10 + (f e11 + (f e12 + (f e13 + (f e14 + (f e15 + (f e16 + (f e17 + (f e18 + (f e19 + (f e20 + (f e21 + (f e22 + (f e23 + (f e24 + (f e25 + (f e26 + (f e27 + (f e28 + (f e29 + (f e30 + (f e31 + (f e32 + (f e33 + (f e34 + (f e35 + (f e36 + (f e37 + (f e38 + (f e39 + (f e40)))))))))))))))))))))))))))))))))))))))) := by
  rw [show (Finset.univ : Finset Link) = {e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32,e33,e34,e35,e36,e37,e38,e39,e40} by decide]
  simp

def incidence (y : Arc → ℝ) : Node → ℝ
  | source => (∑ i, (y (side i sJ) + y (side i sV))) + (y (link e38) + y (link e40))
  | small i J => y (side i JQ) - (y (side i sJ) + y (side i RJ))
  | small i V => y (side i VA) + y (side i VU) - y (side i sV)
  | small i U => y (side i UH) + y (side i UT) - y (side i VU)
  | small i T => y (side i TD) + y (side i TR) - y (side i UT)
  | small i R => y (side i RJ) + y (side i RP) - y (side i TR)
  | small i P => y (side i PA) + y (side i PC) - y (side i RP)
  | small i Q => y (side i QC) + y (side i QD) - y (side i JQ)
  | joint m6 => y (link e0) + y (link e11) - (y (link e12))
  | joint m4 => y (link e1) + y (link e5) - (y (link e6))
  | joint a5 => y (link e2) - (y (link e7) + y (link e8))
  | joint a4 => y (link e3) - (y (link e4) + y (link e5))
  | joint m7 => y (link e4) + y (link e14) - (y (link e15))
  | joint m5 => y (link e6) + y (link e8) - (y (link e9))
  | joint m8 => y (link e7) + y (link e17) - (y (link e18))
  | joint a6 => y (link e9) - (y (link e10) + y (link e11))
  | joint m9 => y (link e10) + y (link e16) - (y (link e19))
  | joint a7 => y (link e12) - (y (link e13) + y (link e14))
  | joint m12 => y (link e13) + y (link e25) - (y (link e26))
  | joint a8 => y (link e15) - (y (link e16) + y (link e17))
  | joint m11 => y (link e18) + y (link e22) - (y (link e23))
  | joint a12 => y (link e19) - (y (link e24) + y (link e25))
  | joint a11 => y (link e20) - (y (link e21) + y (link e22))
  | joint m15 => y (link e21) + y (link e34) - (y (link e35))
  | joint m13 => y (link e23) + y (link e28) - (y (link e29))
  | joint a14 => y (link e24) - (y (link e30) + y (link e31))
  | joint a13 => y (link e26) - (y (link e27) + y (link e28))
  | joint m16 => y (link e27) + y (link e37) - (y (link e38))
  | joint m14 => y (link e29) + y (link e31) - (y (link e32))
  | joint a15 => y (link e30) - (y (link e33) + y (link e34))
  | joint m17 => y (link e32) + y (link e36) - (y (link e39))
  | joint m18 => y (link e33) + y (link e39) - (y (link e40))
  | joint a16 => y (link e35) - (y (link e36) + y (link e37))
  | sink (.inl (i,a)) => -(y (side i VA) + y (side i PA))
  | sink (.inl (i,c)) => -(y (side i PC) + y (side i QC))
  | sink (.inl (i,d)) => -(y (side i TD) + y (side i QD))
  | sink (.inr (.inl A)) => -y (link e1)
  | sink (.inr (.inl B)) => -y (link e2)
  | sink (.inr (.inl C)) => -y (link e3)
  | sink (.inr (.inl D)) => -y (link e20)
  | sink (.inr (.inr _)) => -(∑ i, y (side i UH)) - y (link e0)

set_option maxHeartbeats 8500000 in
theorem divergence (y : Arc → ℝ) (w : Node) :
    div tail head y w = incidence y w := by
  rcases w with _|⟨i,j⟩|u|(⟨i,j⟩|j|z)
  all_goals try cases i
  all_goals try cases j
  all_goals try cases u
  all_goals try cases z
  all_goals simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
      step_sum,link_sum,tail,head,side,link,
      privateSink,big,center,incidence]
  all_goals ring

theorem balanced : FractionalMultiflow tail head source sink demand x := by
  refine ⟨fun e => (positive e).le,fun w => ?_⟩
  rw [divergence]
  have ht (j) : multiflowBalance source sink demand (sink j) = -demand j := by
    simp [multiflowBalance,realEndpointBalance]
  rcases w with _|⟨i,j⟩|u|(⟨i,j⟩|j|z)
  all_goals try rw [ht]
  all_goals try cases u
  all_goals try cases j
  all_goals simp [incidence,multiflowBalance,realEndpointBalance,
    Fintype.sum_sum_type,Fintype.sum_prod_type,letter_sum,house_sum,x,demand]
  all_goals norm_num

end Msverify.Eleven
