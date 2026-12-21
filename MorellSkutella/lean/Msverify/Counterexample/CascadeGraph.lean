/- Two arms, one of which passes through an extra section. -/
import Msverify.Counterexample.NineGraph

namespace Msverify.Cascade

open Nine (Joint Link link_sum)
inductive Front
  | pm6 | pa5 | pa7 | pa4 | pm8 | pm5 | pm9 | pm10 | pa8 | pm12 | pm17 | pa9 | pa11 | pa12 | pa14 | pa13
  deriving DecidableEq, Fintype

inductive Edge
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p15 | p16 | p17 | p18 | p19 | p20 | p21 | p22 | p23
  deriving DecidableEq, Fintype

inductive Label
  | A | B | C | D | E | F | G | H
  deriving DecidableEq, Fintype

inductive Node
  | source
  | back (i : Bool) (j : Joint)
  | front (j : Front)
  | sink (j : Label)
  deriving DecidableEq, Fintype

abbrev Arc := Edge ⊕ (Bool × Link)
abbrev tip (e : Edge) : Arc := .inl e
abbrev arm (i : Bool) (e : Link) : Arc := .inr (i,e)

open Node Front Edge Label Nine.Joint Nine.Link

def tail : Arc → Node
  | .inl p0 => front pm6
  | .inl p1 => front pa5
  | .inl p2 => front pa7
  | .inl p3 => front pa4
  | .inl p4 => front pm8
  | .inl p5 => front pm5
  | .inl p6 => front pm9
  | .inl p7 => front pm5
  | .inl p8 => front pm6
  | .inl p9 => front pm10
  | .inl p10 => front pa8
  | .inl p11 => front pm12
  | .inl p12 => front pm17
  | .inl p13 => front pm8
  | .inl p14 => front pa9
  | .inl p15 => front pm10
  | .inl p16 => front pm9
  | .inl p17 => front pa11
  | .inl p18 => front pa12
  | .inl p19 => source
  | .inl p20 => source
  | .inl p21 => front pa14
  | .inl p22 => front pm12
  | .inl p23 => front pa13
  | .inr (i,e0) => back i m6
  | .inr (i,e1) => back i a5
  | .inr (i,e2) => back i a7
  | .inr (i,e3) => back i a4
  | .inr (i,e4) => back i m8
  | .inr (i,e5) => back i m5
  | .inr (i,e6) => back i m9
  | .inr (i,e7) => back i m5
  | .inr (i,e8) => back i m6
  | .inr (i,e9) => back i m10
  | .inr (i,e10) => back i a8
  | .inr (i,e11) => back i m12
  | .inr (i,e12) => back i m17
  | .inr (i,e13) => back i m8
  | .inr (i,e14) => back i a9
  | .inr (i,e15) => back i m10
  | .inr (i,e16) => back i m9
  | .inr (i,e17) => back i a11
  | .inr (i,e18) => back i a12
  | .inr (i,e19) => back i m13
  | .inr (i,e20) => back i m14
  | .inr (i,e21) => back i a14
  | .inr (i,e22) => back i m12
  | .inr (i,e23) => back i a13
  | .inr (i,e24) => back i m18
  | .inr (i,e25) => back i m13
  | .inr (i,e26) => back i m15
  | .inr (i,e27) => back i m16
  | .inr (i,e28) => back i m14
  | .inr (i,e29) => back i a15
  | .inr (_,e30) => source
  | .inr (i,e31) => back i m15
  | .inr (i,e32) => back i m16
  | .inr (i,e33) => back i m17
  | .inr (i,e34) => back i m18
  | .inr (_,e35) => source

def head : Arc → Node
  | .inl p0 => sink H
  | .inl p1 => sink A
  | .inl p2 => sink B
  | .inl p3 => sink C
  | .inl p4 => front pa4
  | .inl p5 => front pa4
  | .inl p6 => front pa5
  | .inl p7 => front pa5
  | .inl p8 => front pm5
  | .inl p9 => front pm6
  | .inl p10 => front pa7
  | .inl p11 => front pa7
  | .inl p12 => front pa8
  | .inl p13 => front pa8
  | .inl p14 => front pm8
  | .inl p15 => front pa9
  | .inl p16 => front pa9
  | .inl p17 => front pm9
  | .inl p18 => front pm10
  | .inl p19 => front pa11
  | .inl p20 => front pa11
  | .inl p21 => front pa12
  | .inl p22 => front pa12
  | .inl p23 => front pm12
  | .inr (true,e0) => front pm17
  | .inr (false,e0) => sink H
  | .inr (true,e1) => front pa14
  | .inr (false,e1) => sink E
  | .inr (true,e2) => front pa13
  | .inr (false,e2) => sink F
  | .inr (true,e3) => sink D
  | .inr (false,e3) => sink G
  | .inr (i,e4) => back i a4
  | .inr (i,e5) => back i a4
  | .inr (i,e6) => back i a5
  | .inr (i,e7) => back i a5
  | .inr (i,e8) => back i m5
  | .inr (i,e9) => back i m6
  | .inr (i,e10) => back i a7
  | .inr (i,e11) => back i a7
  | .inr (i,e12) => back i a8
  | .inr (i,e13) => back i a8
  | .inr (i,e14) => back i m8
  | .inr (i,e15) => back i a9
  | .inr (i,e16) => back i a9
  | .inr (i,e17) => back i m9
  | .inr (i,e18) => back i m10
  | .inr (i,e19) => back i a11
  | .inr (i,e20) => back i a11
  | .inr (i,e21) => back i a12
  | .inr (i,e22) => back i a12
  | .inr (i,e23) => back i m12
  | .inr (i,e24) => back i a13
  | .inr (i,e25) => back i a13
  | .inr (i,e26) => back i m13
  | .inr (i,e27) => back i a14
  | .inr (i,e28) => back i a14
  | .inr (i,e29) => back i m14
  | .inr (i,e30) => back i a15
  | .inr (i,e31) => back i a15
  | .inr (i,e32) => back i m15
  | .inr (i,e33) => back i m16
  | .inr (i,e34) => back i m17
  | .inr (i,e35) => back i m18

def rank : Node → ℕ
  | source => 0
  | back _ m6 => 10
  | back _ a5 => 12
  | back _ a7 => 13
  | back _ a4 => 12
  | back _ m8 => 11
  | back _ m5 => 11
  | back _ m9 => 8
  | back _ m10 => 9
  | back _ a8 => 12
  | back _ m12 => 7
  | back _ m17 => 2
  | back _ a9 => 10
  | back _ a11 => 7
  | back _ a12 => 8
  | back _ m13 => 5
  | back _ m14 => 6
  | back _ a14 => 7
  | back _ a13 => 6
  | back _ m18 => 1
  | back _ m15 => 4
  | back _ m16 => 3
  | back _ a15 => 5
  | front pm6 => 30
  | front pa5 => 32
  | front pa7 => 33
  | front pa4 => 32
  | front pm8 => 31
  | front pm5 => 31
  | front pm9 => 28
  | front pm10 => 29
  | front pa8 => 32
  | front pm12 => 27
  | front pm17 => 22
  | front pa9 => 30
  | front pa11 => 27
  | front pa12 => 28
  | front pa14 => 27
  | front pa13 => 26
  | sink _ => 42

theorem dag : IsRankedDAG tail head := by
  refine ⟨rank,?_⟩
  rintro (u|⟨i,k⟩)
  · cases u <;> simp [rank,tail,head]
  · cases i <;> cases k <;> simp [rank,tail,head]

def demand : Label → ℝ
  | C => 54
  | D => 50
  | G => 49
  | _ => 66

def first : Edge → ℝ
  | p0 => 38
  | p1 => 66
  | p2 => 66
  | p3 => 54
  | p4 => 41
  | p5 => 13
  | p6 => 12
  | p7 => 54
  | p8 => 67
  | p9 => 105
  | p10 => 55
  | p11 => 11
  | p12 => 29
  | p13 => 26
  | p14 => 67
  | p15 => 14
  | p16 => 53
  | p17 => 65
  | p18 => 119
  | p19 => 64
  | p20 => 1
  | p21 => 65
  | p22 => 54
  | p23 => 65

def second (i : Bool) : Link → ℝ
  | e0 => if i then 29 else 28
  | e1 => if i then 65 else 66
  | e2 => if i then 65 else 66
  | e3 => if i then 50 else 49
  | e4 => if i then 31 else 31
  | e5 => if i then 19 else 18
  | e6 => if i then 17 else 17
  | e7 => if i then 48 else 49
  | e8 => if i then 67 else 67
  | e9 => if i then 96 else 95
  | e10 => if i then 50 else 51
  | e11 => if i then 15 else 15
  | e12 => if i then 14 else 15
  | e13 => if i then 36 else 36
  | e14 => if i then 67 else 67
  | e15 => if i then 19 else 19
  | e16 => if i then 48 else 48
  | e17 => if i then 65 else 65
  | e18 => if i then 115 else 114
  | e19 => if i then 31 else 33
  | e20 => if i then 34 else 32
  | e21 => if i then 65 else 65
  | e22 => if i then 50 else 49
  | e23 => if i then 65 else 64
  | e24 => if i then 47 else 49
  | e25 => if i then 18 else 15
  | e26 => if i then 49 else 48
  | e27 => if i then 50 else 49
  | e28 => if i then 15 else 16
  | e29 => if i then 49 else 48
  | e30 => if i then 31 else 29
  | e31 => if i then 18 else 19
  | e32 => if i then 67 else 67
  | e33 => if i then 117 else 116
  | e34 => if i then 131 else 131
  | e35 => if i then 178 else 180

def x : Arc → ℝ
  | .inl e => first e
  | .inr (i,e) => second i e

theorem positive (e : Arc) : 0 < x e := by
  rcases e with e|⟨i,e⟩
  · cases e <;> norm_num [x,first]
  · cases e <;> cases i <;> norm_num [x,second]

theorem demand_bounds (i : Label) : 49 ≤ demand i ∧ demand i ≤ 66 := by
  cases i <;> norm_num [demand]

set_option maxHeartbeats 1300000 in
theorem edge_sum {M : Type*} [AddCommMonoid M] (f : Edge → M) :
    ∑ u, f u = f p0 + (f p1 + (f p2 + (f p3 + (f p4 + (f p5 + (f p6 + (f p7 + (f p8 + (f p9 + (f p10 + (f p11 + (f p12 + (f p13 + (f p14 + (f p15 + (f p16 + (f p17 + (f p18 + (f p19 + (f p20 + (f p21 + (f p22 + (f p23))))))))))))))))))))))) := by
  rw [show (Finset.univ : Finset Edge) = {p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23} by decide]
  simp

set_option maxHeartbeats 1300000 in
theorem label_sum {M : Type*} [AddCommMonoid M] (f : Label → M) :
    ∑ u, f u = f A + (f B + (f C + (f D + (f E + (f F + (f G + (f H))))))) := by
  rw [show (Finset.univ : Finset Label) = {A,B,C,D,E,F,G,H} by decide]
  simp

def incidence (y : Arc → ℝ) : Node → ℝ
  | source => y (tip p19) + y (tip p20) + (∑ i, (y (arm i e30) + y (arm i e35)))
  | back i m6 => y (arm i e0) + y (arm i e8) - (y (arm i e9))
  | back i a5 => y (arm i e1) - (y (arm i e6) + y (arm i e7))
  | back i a7 => y (arm i e2) - (y (arm i e10) + y (arm i e11))
  | back i a4 => y (arm i e3) - (y (arm i e4) + y (arm i e5))
  | back i m8 => y (arm i e4) + y (arm i e13) - (y (arm i e14))
  | back i m5 => y (arm i e5) + y (arm i e7) - (y (arm i e8))
  | back i m9 => y (arm i e6) + y (arm i e16) - (y (arm i e17))
  | back i m10 => y (arm i e9) + y (arm i e15) - (y (arm i e18))
  | back i a8 => y (arm i e10) - (y (arm i e12) + y (arm i e13))
  | back i m12 => y (arm i e11) + y (arm i e22) - (y (arm i e23))
  | back i m17 => y (arm i e12) + y (arm i e33) - (y (arm i e34))
  | back i a9 => y (arm i e14) - (y (arm i e15) + y (arm i e16))
  | back i a11 => y (arm i e17) - (y (arm i e19) + y (arm i e20))
  | back i a12 => y (arm i e18) - (y (arm i e21) + y (arm i e22))
  | back i m13 => y (arm i e19) + y (arm i e25) - (y (arm i e26))
  | back i m14 => y (arm i e20) + y (arm i e28) - (y (arm i e29))
  | back i a14 => y (arm i e21) - (y (arm i e27) + y (arm i e28))
  | back i a13 => y (arm i e23) - (y (arm i e24) + y (arm i e25))
  | back i m18 => y (arm i e24) + y (arm i e34) - (y (arm i e35))
  | back i m15 => y (arm i e26) + y (arm i e31) - (y (arm i e32))
  | back i m16 => y (arm i e27) + y (arm i e32) - (y (arm i e33))
  | back i a15 => y (arm i e29) - (y (arm i e30) + y (arm i e31))
  | front pm6 => y (tip p0) + y (tip p8) - (y (tip p9))
  | front pa5 => y (tip p1) - (y (tip p6) + y (tip p7))
  | front pa7 => y (tip p2) - (y (tip p10) + y (tip p11))
  | front pa4 => y (tip p3) - (y (tip p4) + y (tip p5))
  | front pm8 => y (tip p4) + y (tip p13) - (y (tip p14))
  | front pm5 => y (tip p5) + y (tip p7) - (y (tip p8))
  | front pm9 => y (tip p6) + y (tip p16) - (y (tip p17))
  | front pm10 => y (tip p9) + y (tip p15) - (y (tip p18))
  | front pa8 => y (tip p10) - (y (tip p12) + y (tip p13))
  | front pm12 => y (tip p11) + y (tip p22) - (y (tip p23))
  | front pm17 => y (tip p12) - (y (arm true e0))
  | front pa9 => y (tip p14) - (y (tip p15) + y (tip p16))
  | front pa11 => y (tip p17) - (y (tip p19) + y (tip p20))
  | front pa12 => y (tip p18) - (y (tip p21) + y (tip p22))
  | front pa14 => y (tip p21) - (y (arm true e1))
  | front pa13 => y (tip p23) - (y (arm true e2))
  | sink A => -y (tip p1)
  | sink B => -y (tip p2)
  | sink C => -y (tip p3)
  | sink D => -y (arm true e3)
  | sink E => -y (arm false e1)
  | sink F => -y (arm false e2)
  | sink G => -y (arm false e3)
  | sink H => -(y (tip p0) + y (arm false e0))

set_option maxHeartbeats 16000000 in
theorem divergence (y : Arc → ℝ) (w : Node) :
    div tail head y w = incidence y w := by
  rcases w with _|⟨i,j⟩|j|j
  all_goals try cases j
  all_goals try cases i
  all_goals simp [div,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,
    edge_sum,link_sum,tail,head,tip,arm,incidence]

end Msverify.Cascade
