/- Explicit vertex equations in each block. The finite checks concern
   incidence, with the unknown integer loads left symbolic. -/
import Msverify.EstablishedBounds.UnboundedBalance

namespace Msverify.Unbounded

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem lookup {r a : ℕ} (t : Fin a → Endpt r) (h : Fin a → Fin r)
    (y : Fin a → ℤ) (l : Fin r) (v : Finset (Fin a) × Finset (Fin a))
    (e : (Finset.univ.filter (fun i => t i = loc l),
      Finset.univ.filter (fun i => h i = l)) = v) :
    core t h y l = (∑ i ∈ v.1, y i) - ∑ i ∈ v.2, y i := by
  subst v
  simp [core,div,loc]

def tableP : Fin 16 → Finset (Fin 23) × Finset (Fin 23) :=
  ![
    (∅,{0,22}),(∅,{1}),(∅,{2}),
    (∅,{3}),({3},{4,5}),({1},{6,7}),
    ({5,7},{8}),({0,8},{9}),({2},{10,11}),
    ({10},{12,13}),({4,13},{14}),({14},{15,16}),
    ({6,16},{17}),({9,15},{18}),({18},{19,20}),
    ({11,20},{21})]

theorem checkP : ∀ v, (Finset.univ.filter (fun e => pt e = loc v),
    Finset.univ.filter (fun e => ph e = v)) = tableP v := by decide +kernel

structure RP (y : Fin 23 → ℤ) (z : Fin 4 → ℤ) : Prop where
  H : z 0 = y 0 + y 22
  A : z 1 = y 1
  B : z 2 = y 2
  C : z 3 = y 3
  a4 : y 3 = y 4 + y 5
  a5 : y 1 = y 6 + y 7
  m5 : y 8 = y 5 + y 7
  m6 : y 9 = y 0 + y 8
  a7 : y 2 = y 10 + y 11
  a8 : y 10 = y 12 + y 13
  m8 : y 14 = y 4 + y 13
  a9 : y 14 = y 15 + y 16
  m9 : y 17 = y 6 + y 16
  m10 : y 18 = y 9 + y 15
  a11 : y 18 = y 19 + y 20
  m11 : y 21 = y 11 + y 20

theorem rowsP (y : Fin 23 → ℤ) (z : Fin 4 → ℤ) :
    RP y z ↔ ∀ l, core pt ph y l + plug (by decide) z l = 0 := by
  simp_rw [lookup _ _ _ _ _ (checkP _)]
  constructor
  · intro h l
    cases h
    fin_cases l <;>
      simp +decide [tableP,plug,Fin.sum_univ_succ,Finset.sum_insert] <;> omega
  intro h
  simp +decide [Fin.forall_fin_succ,tableP,plug,Fin.sum_univ_succ,Finset.sum_insert] at h
  constructor <;> omega

def tableM : Fin 25 → Finset (Fin 38) × Finset (Fin 38) :=
  ![
    ({6},{7}),(∅,{2,3}),(∅,{14,15}),
    (∅,{0,1}),({0,3},{4}),({4},{5,6}),
    ({5},{8,9}),({7,9},{10}),({1,10},{11}),
    ({11},{12,13}),({2,15},{16}),({16},{17,18}),
    ({8,18},{19}),({12},{20,21}),({17,21},{22}),
    ({20},{23,24}),({22,24},{25}),({14},{26,27}),
    ({25,27},{28}),({28},{29,30}),({19,30},{31}),
    ({26,31},{32}),({29},{33,34}),({13,34},{35}),
    ({33},{36,37})]

theorem checkM : ∀ v, (Finset.univ.filter (fun e => mt e = loc v),
    Finset.univ.filter (fun e => mh e = v)) = tableM v := by decide +kernel

structure RM (y : Fin 38 → ℤ) (z : Fin 4 → ℤ) : Prop where
  m14 : y 7 = y 6 + z 0
  a13 : z 1 = y 2 + y 3
  a18 : z 2 = y 14 + y 15
  a12 : z 3 = y 0 + y 1
  m13 : y 4 = y 0 + y 3
  a14 : y 4 = y 5 + y 6
  a15 : y 5 = y 8 + y 9
  m15 : y 10 = y 7 + y 9
  m16 : y 11 = y 1 + y 10
  a17 : y 11 = y 12 + y 13
  m18 : y 16 = y 2 + y 15
  a19 : y 16 = y 17 + y 18
  m19 : y 19 = y 8 + y 18
  a20 : y 12 = y 20 + y 21
  m20 : y 22 = y 17 + y 21
  a21 : y 20 = y 23 + y 24
  m21 : y 25 = y 22 + y 24
  a22 : y 14 = y 26 + y 27
  m22 : y 28 = y 25 + y 27
  a23 : y 28 = y 29 + y 30
  m23 : y 31 = y 19 + y 30
  m24 : y 32 = y 26 + y 31
  a26 : y 29 = y 33 + y 34
  m26 : y 35 = y 13 + y 34
  a29 : y 33 = y 36 + y 37

theorem rowsM (y : Fin 38 → ℤ) (z : Fin 4 → ℤ) :
    RM y z ↔ ∀ l, core mt mh y l + plug (by decide) z l = 0 := by
  simp_rw [lookup _ _ _ _ _ (checkM _)]
  constructor
  · intro h l
    cases h
    fin_cases l <;>
      simp +decide [tableM,plug,Fin.sum_univ_succ,Finset.sum_insert] <;> omega
  intro h
  simp +decide [Fin.forall_fin_succ,tableM,plug,Fin.sum_univ_succ,Finset.sum_insert] at h
  constructor <;> omega

def tableT : Fin 11 → Finset (Fin 15) × Finset (Fin 15) :=
  ![
    ({12},{13}),(∅,{0,1}),(∅,{6,7}),
    (∅,{2,3}),({0,3},{4}),({4},{5}),
    ({1,7},{8}),({5},{9,10}),({8,10},{11}),
    ({2,11},{12}),({6,13},{14})]

theorem checkT : ∀ v, (Finset.univ.filter (fun e => tt e = loc v),
    Finset.univ.filter (fun e => th e = v)) = tableT v := by decide +kernel

structure RT (y : Fin 15 → ℤ) (z : Fin 4 → ℤ) : Prop where
  m33 : y 13 = y 12 + z 0
  a25 : z 1 = y 0 + y 1
  a30 : z 2 = y 6 + y 7
  a27 : z 3 = y 2 + y 3
  m27 : y 4 = y 0 + y 3
  m28 : y 4 = y 5
  m30 : y 8 = y 1 + y 7
  a31 : y 5 = y 9 + y 10
  m31 : y 11 = y 8 + y 10
  m32 : y 12 = y 2 + y 11
  m34 : y 14 = y 6 + y 13

theorem rowsT (y : Fin 15 → ℤ) (z : Fin 4 → ℤ) :
    RT y z ↔ ∀ l, core tt th y l + plug (by decide) z l = 0 := by
  simp_rw [lookup _ _ _ _ _ (checkT _)]
  constructor
  · intro h l
    cases h
    fin_cases l <;>
      simp +decide [tableT,plug,Fin.sum_univ_succ,Finset.sum_insert] <;> omega
  intro h
  simp +decide [Fin.forall_fin_succ,tableT,plug,Fin.sum_univ_succ,Finset.sum_insert] at h
  constructor <;> omega

theorem edgeP (y : Fin 23 → ℤ) : edge pt y = ![y 12,y 17,y 19,y 21] := by
  have h : ∀ b, Finset.univ.filter (fun e => pt e = wire b) =
      {![12,17,19,21] b} := by decide +kernel
  funext b
  rw [edge,h,Finset.sum_singleton]
  fin_cases b <;> rfl

theorem edgeM (y : Fin 38 → ℤ) : edge mt y = ![y 37,y 32,y 36,y 35] := by
  have h : ∀ b, Finset.univ.filter (fun e => mt e = wire b) =
      {![37,32,36,35] b} := by decide +kernel
  funext b
  rw [edge,h,Finset.sum_singleton]
  fin_cases b <;> rfl

theorem prev_zero {n : ℕ} (y : Arc n → ℤ) : prev y 0 = edge pt (P y) := by
  simp [prev]

theorem prev_succ {n : ℕ} (y : Arc n → ℤ) (i : Fin n) :
    prev y i.succ = edge mt (M y i) := by
  simp [prev]

theorem balance {n : ℕ} (y : Arc n → ℤ) (d : Fin 4 → ℤ) :
    (RP (P y) d ∧ (∀ i, RM (M y i) (prev y i.castSucc)) ∧ RT (T y) (prev y (Fin.last n))) ↔
    ∀ w, div (tail n) (head n) y w = intMultiflowBalance none sink d w := by
  simp_rw [rowsP,rowsM,rowsT,← rows_iff]
  rfl

end Msverify.Unbounded
