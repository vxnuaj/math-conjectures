import Pivot.Cycle
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
variable {X Y Z : Type} {P : Arr X Y Z}


theorem deny {p v : Cell X Y Z} (h : cut P p v) (hp : P p)
    (a : ¬ P (p.1,p.2.1,v.2.2)) (b : ¬ P (p.1,v.2.1,p.2.2)) (c : ¬ P (p.1,v.2.1,v.2.2))
    (d : ¬ P (v.1,p.2.1,p.2.2)) (e : ¬ P (v.1,p.2.1,v.2.2)) (f : ¬ P (v.1,v.2.1,p.2.2)) :
    False := h.2 ⟨hp,h.1,a,b,c,d,e,f⟩

theorem removed {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v) :
    Opp P p v := Classical.byContradiction fun n => h ⟨hv,n⟩

theorem lost {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v) (n : ¬P p) :
    False := n (removed h hv).1

theorem erased0 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (p.1,p.2.1,v.2.2)) : False := (removed h hv).2.2.1 n

theorem erased1 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (p.1,v.2.1,p.2.2)) : False := (removed h hv).2.2.2.1 n

theorem erased2 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (p.1,v.2.1,v.2.2)) : False := (removed h hv).2.2.2.2.1 n

theorem erased3 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (v.1,p.2.1,p.2.2)) : False := (removed h hv).2.2.2.2.2.1 n

theorem erased4 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (v.1,p.2.1,v.2.2)) : False := (removed h hv).2.2.2.2.2.2.1 n

theorem erased5 {p v : Cell X Y Z} (h : ¬cut P p v) (hv : P v)
    (n : P (v.1,v.2.1,p.2.2)) : False := (removed h hv).2.2.2.2.2.2.2 n

/-- A pivot preserves all three plane tests and the exclusion of dual failures. -/
theorem cut_good (hg : Good P) (p : Cell X Y Z) : Good (cut P p) := by
  constructor
  · intro x y b z c e0 e1 e2 e3
    let q : Cell X Y Z := (x,y,z)
    let r : Cell X Y Z := (x,b,c)
    exact
      Classical.byCases (p := P (q.1,q.2.1,r.2.2)) (fun t0 =>
      let hs1_0 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_0 => erased5 e2 t0 s1_0)
      let hs1_1 : ¬P (q.1,p.2.1,r.2.2) := (fun s1_1 => erased4 e2 t0 s1_1)
      let hs1_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_2 => erased3 e2 t0 s1_2)
      let hs1_3 : ¬P (p.1,q.2.1,r.2.2) := (fun s1_3 => erased2 e2 t0 s1_3)
      let hs1_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_4 => erased1 e2 t0 s1_4)
      let hs1_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s1_5 => erased0 e2 t0 s1_5)
      let hs1_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_6 => lost e2 t0 s1_6)
      Classical.byCases (p := P (q.1,r.2.1,q.2.2)) (fun t1 =>
      let hs2_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s2_0 => erased5 e3 t1 s2_0)
      let hs2_3 : ¬P (p.1,r.2.1,p.2.2) := (fun s2_3 => erased1 e3 t1 s2_3)
      let hs2_5 : P (p.1,r.2.1,r.2.2) := Classical.byContradiction (fun s2_5 => deny e1 hs1_6 hs1_5 hs2_3 s2_5 hs1_2 hs1_1 hs2_0)
      hg.planeX p.1 p.2.1 r.2.1 p.2.2 r.2.2 hs1_6 hs2_5 hs1_5 hs2_3) (fun t1 =>
      let hs2_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s2_0 => hg.planeX q.1 q.2.1 r.2.1 q.2.2 p.2.2 e0.1 s2_0 hs1_0 t1)
      let hs2_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s2_1 => hg.planeX q.1 p.2.1 r.2.1 q.2.2 r.2.2 s2_1 e1.1 hs1_1 t1)
      Classical.byCases (p := P (p.1,q.2.1,q.2.2)) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,q.2.2) := Classical.byContradiction (fun s3_0 => hg.planeX p.1 p.2.1 q.2.1 p.2.2 q.2.2 hs1_6 t2 s3_0 hs1_4)
      Classical.byCases (p := P (p.1,r.2.1,r.2.2)) (fun t3 =>
      let hs4_0 : ¬P (p.1,r.2.1,q.2.2) := (fun s4_0 => hg.dual p.1 q.1 q.2.1 r.2.1 r.2.2 q.2.2 hs1_3 t1 t2 t3 s4_0 t0 e0.1 e1.1)
      hg.planeX p.1 p.2.1 r.2.1 q.2.2 r.2.2 hs3_0 t3 hs1_5 hs4_0) (fun t3 =>
      let hs4_0 : P (p.1,r.2.1,p.2.2) := Classical.byContradiction (fun s4_0 => deny e1 hs1_6 hs1_5 s4_0 t3 hs1_2 hs1_1 hs2_0)
      hg.planeY r.2.1 p.1 q.1 p.2.2 r.2.2 hs4_0 e1.1 t3 hs2_0)) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,q.2.2) := Classical.byContradiction (fun s3_0 => deny e0 hs1_6 s3_0 hs1_4 t2 hs1_2 hs2_1 hs1_0)
      hg.planeZ q.2.2 p.1 q.1 p.2.1 q.2.1 hs3_0 e0.1 t2 hs2_1))) (fun t0 =>
      let hs1_0 : P (q.1,r.2.1,q.2.2) := Classical.byContradiction (fun s1_0 => hg.planeX q.1 q.2.1 r.2.1 q.2.2 r.2.2 e0.1 e1.1 t0 s1_0)
      let hs1_1 : ¬P (q.1,r.2.1,p.2.2) := (fun s1_1 => erased5 e3 hs1_0 s1_1)
      let hs1_2 : ¬P (q.1,p.2.1,q.2.2) := (fun s1_2 => erased4 e3 hs1_0 s1_2)
      let hs1_3 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_3 => erased3 e3 hs1_0 s1_3)
      let hs1_4 : ¬P (p.1,r.2.1,q.2.2) := (fun s1_4 => erased2 e3 hs1_0 s1_4)
      let hs1_5 : ¬P (p.1,r.2.1,p.2.2) := (fun s1_5 => erased1 e3 hs1_0 s1_5)
      let hs1_6 : ¬P (p.1,p.2.1,q.2.2) := (fun s1_6 => erased0 e3 hs1_0 s1_6)
      let hs1_7 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_7 => lost e3 hs1_0 s1_7)
      let hs1_8 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_8 => hg.planeX q.1 q.2.1 r.2.1 p.2.2 r.2.2 s1_8 e1.1 t0 hs1_1)
      let hs1_9 : ¬P (q.1,p.2.1,r.2.2) := (fun s1_9 => hg.planeX q.1 p.2.1 q.2.1 r.2.2 q.2.2 s1_9 e0.1 hs1_2 t0)
      Classical.byCases (p := P (p.1,q.2.1,q.2.2)) (fun t1 =>
      let hs2_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => hg.planeX p.1 p.2.1 q.2.1 p.2.2 q.2.2 hs1_7 t1 hs1_6 s2_0)
      Classical.byCases (p := P (p.1,r.2.1,r.2.2)) (fun t2 =>
      let hs3_0 : ¬P (p.1,q.2.1,r.2.2) := (fun s3_0 => hg.dual p.1 q.1 r.2.1 q.2.1 q.2.2 r.2.2 hs1_4 t0 t2 t1 s3_0 hs1_0 e1.1 e0.1)
      hg.planeX p.1 q.2.1 r.2.1 p.2.2 r.2.2 hs2_0 t2 hs3_0 hs1_5) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,r.2.2) := Classical.byContradiction (fun s3_0 => deny e1 hs1_7 s3_0 hs1_5 t2 hs1_3 hs1_9 hs1_1)
      hg.planeZ r.2.2 p.1 q.1 p.2.1 r.2.1 hs3_0 e1.1 t2 hs1_9)) (fun t1 =>
      let hs2_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => deny e0 hs1_7 hs1_6 s2_0 t1 hs1_3 hs1_2 hs1_8)
      hg.planeY q.2.1 p.1 q.1 p.2.2 q.2.2 hs2_0 e0.1 t1 hs1_8))
  · intro y x a z c e0 e1 e2 e3
    let q : Cell X Y Z := (x,y,z)
    let r : Cell X Y Z := (a,y,c)
    exact
      Classical.byCases (p := P (q.1,q.2.1,r.2.2)) (fun t0 =>
      let hs1_0 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_0 => erased5 e2 t0 s1_0)
      let hs1_1 : ¬P (q.1,p.2.1,r.2.2) := (fun s1_1 => erased4 e2 t0 s1_1)
      let hs1_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_2 => erased3 e2 t0 s1_2)
      let hs1_3 : ¬P (p.1,q.2.1,r.2.2) := (fun s1_3 => erased2 e2 t0 s1_3)
      let hs1_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_4 => erased1 e2 t0 s1_4)
      let hs1_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s1_5 => erased0 e2 t0 s1_5)
      let hs1_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_6 => lost e2 t0 s1_6)
      Classical.byCases (p := P (r.1,q.2.1,q.2.2)) (fun t1 =>
      let hs2_0 : ¬P (r.1,q.2.1,p.2.2) := (fun s2_0 => erased5 e3 t1 s2_0)
      let hs2_2 : ¬P (r.1,p.2.1,p.2.2) := (fun s2_2 => erased3 e3 t1 s2_2)
      let hs2_5 : P (r.1,p.2.1,r.2.2) := Classical.byContradiction (fun s2_5 => deny e1 hs1_6 hs1_5 hs1_4 hs1_3 hs2_2 s2_5 hs2_0)
      hg.planeY p.2.1 p.1 r.1 p.2.2 r.2.2 hs1_6 hs2_5 hs1_5 hs2_2) (fun t1 =>
      let hs2_0 : ¬P (r.1,q.2.1,p.2.2) := (fun s2_0 => hg.planeY q.2.1 q.1 r.1 q.2.2 p.2.2 e0.1 s2_0 hs1_0 t1)
      let hs2_1 : ¬P (p.1,q.2.1,q.2.2) := (fun s2_1 => hg.planeY q.2.1 p.1 r.1 q.2.2 r.2.2 s2_1 e1.1 hs1_3 t1)
      Classical.byCases (p := P (q.1,p.2.1,q.2.2)) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,q.2.2) := Classical.byContradiction (fun s3_0 => hg.planeY p.2.1 p.1 q.1 p.2.2 q.2.2 hs1_6 t2 s3_0 hs1_2)
      Classical.byCases (p := P (r.1,p.2.1,r.2.2)) (fun t3 =>
      let hs4_0 : ¬P (r.1,p.2.1,q.2.2) := (fun s4_0 => hg.dual q.1 r.1 p.2.1 q.2.1 r.2.2 q.2.2 hs1_1 t1 t2 t0 e0.1 t3 s4_0 e1.1)
      hg.planeY p.2.1 p.1 r.1 q.2.2 r.2.2 hs3_0 t3 hs1_5 hs4_0) (fun t3 =>
      let hs4_0 : P (r.1,p.2.1,p.2.2) := Classical.byContradiction (fun s4_0 => deny e1 hs1_6 hs1_5 hs1_4 hs1_3 s4_0 t3 hs2_0)
      hg.planeX r.1 p.2.1 q.2.1 p.2.2 r.2.2 hs4_0 e1.1 t3 hs2_0)) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,q.2.2) := Classical.byContradiction (fun s3_0 => deny e0 hs1_6 s3_0 hs1_4 hs2_1 hs1_2 t2 hs1_0)
      hg.planeZ q.2.2 p.1 q.1 p.2.1 q.2.1 hs3_0 e0.1 hs2_1 t2))) (fun t0 =>
      let hs1_0 : P (r.1,q.2.1,q.2.2) := Classical.byContradiction (fun s1_0 => hg.planeY q.2.1 q.1 r.1 q.2.2 r.2.2 e0.1 e1.1 t0 s1_0)
      let hs1_1 : ¬P (r.1,q.2.1,p.2.2) := (fun s1_1 => erased5 e3 hs1_0 s1_1)
      let hs1_2 : ¬P (r.1,p.2.1,q.2.2) := (fun s1_2 => erased4 e3 hs1_0 s1_2)
      let hs1_3 : ¬P (r.1,p.2.1,p.2.2) := (fun s1_3 => erased3 e3 hs1_0 s1_3)
      let hs1_4 : ¬P (p.1,q.2.1,q.2.2) := (fun s1_4 => erased2 e3 hs1_0 s1_4)
      let hs1_5 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_5 => erased1 e3 hs1_0 s1_5)
      let hs1_6 : ¬P (p.1,p.2.1,q.2.2) := (fun s1_6 => erased0 e3 hs1_0 s1_6)
      let hs1_7 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_7 => lost e3 hs1_0 s1_7)
      let hs1_8 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_8 => hg.planeY q.2.1 q.1 r.1 p.2.2 r.2.2 s1_8 e1.1 t0 hs1_1)
      let hs1_9 : ¬P (p.1,q.2.1,r.2.2) := (fun s1_9 => hg.planeY q.2.1 p.1 q.1 r.2.2 q.2.2 s1_9 e0.1 hs1_4 t0)
      Classical.byCases (p := P (q.1,p.2.1,q.2.2)) (fun t1 =>
      let hs2_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => hg.planeY p.2.1 p.1 q.1 p.2.2 q.2.2 hs1_7 t1 hs1_6 s2_0)
      Classical.byCases (p := P (r.1,p.2.1,r.2.2)) (fun t2 =>
      let hs3_0 : ¬P (q.1,p.2.1,r.2.2) := (fun s3_0 => hg.dual q.1 r.1 q.2.1 p.2.1 r.2.2 q.2.2 t0 hs1_2 e0.1 s3_0 t1 e1.1 hs1_0 t2)
      hg.planeY p.2.1 q.1 r.1 p.2.2 r.2.2 hs2_0 t2 hs3_0 hs1_3) (fun t2 =>
      let hs3_0 : P (p.1,p.2.1,r.2.2) := Classical.byContradiction (fun s3_0 => deny e1 hs1_7 s3_0 hs1_5 hs1_9 hs1_3 t2 hs1_1)
      hg.planeZ r.2.2 p.1 r.1 p.2.1 q.2.1 hs3_0 e1.1 hs1_9 t2)) (fun t1 =>
      let hs2_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => deny e0 hs1_7 hs1_6 hs1_5 hs1_4 s2_0 t1 hs1_8)
      hg.planeX q.1 p.2.1 q.2.1 p.2.2 q.2.2 hs2_0 e0.1 t1 hs1_8))
  · intro z x a y b e0 e1 e2 e3
    let q : Cell X Y Z := (x,y,z)
    let r : Cell X Y Z := (a,b,z)
    exact
      Classical.byCases (p := P (q.1,r.2.1,q.2.2)) (fun t0 =>
      let hs1_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s1_0 => erased5 e2 t0 s1_0)
      let hs1_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s1_1 => erased4 e2 t0 s1_1)
      let hs1_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_2 => erased3 e2 t0 s1_2)
      let hs1_3 : ¬P (p.1,r.2.1,q.2.2) := (fun s1_3 => erased2 e2 t0 s1_3)
      let hs1_4 : ¬P (p.1,r.2.1,p.2.2) := (fun s1_4 => erased1 e2 t0 s1_4)
      let hs1_5 : ¬P (p.1,p.2.1,q.2.2) := (fun s1_5 => erased0 e2 t0 s1_5)
      let hs1_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_6 => lost e2 t0 s1_6)
      Classical.byCases (p := P (r.1,q.2.1,q.2.2)) (fun t1 =>
      let hs2_1 : ¬P (r.1,p.2.1,q.2.2) := (fun s2_1 => erased4 e3 t1 s2_1)
      let hs2_2 : ¬P (r.1,p.2.1,p.2.2) := (fun s2_2 => erased3 e3 t1 s2_2)
      let hs2_5 : P (r.1,r.2.1,p.2.2) := Classical.byContradiction (fun s2_5 => deny e1 hs1_6 hs1_5 hs1_4 hs1_3 hs2_2 hs2_1 s2_5)
      hg.planeZ p.2.2 p.1 r.1 p.2.1 r.2.1 hs1_6 hs2_5 hs1_4 hs2_2) (fun t1 =>
      let hs2_0 : ¬P (r.1,p.2.1,q.2.2) := (fun s2_0 => hg.planeZ q.2.2 q.1 r.1 q.2.1 p.2.1 e0.1 s2_0 hs1_1 t1)
      let hs2_1 : ¬P (p.1,q.2.1,q.2.2) := (fun s2_1 => hg.planeZ q.2.2 p.1 r.1 q.2.1 r.2.1 s2_1 e1.1 hs1_3 t1)
      Classical.byCases (p := P (q.1,q.2.1,p.2.2)) (fun t2 =>
      let hs3_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s3_0 => hg.planeZ p.2.2 p.1 q.1 p.2.1 q.2.1 hs1_6 t2 s3_0 hs1_2)
      Classical.byCases (p := P (r.1,r.2.1,p.2.2)) (fun t3 =>
      let hs4_0 : ¬P (r.1,q.2.1,p.2.2) := (fun s4_0 => hg.dual q.1 r.1 r.2.1 q.2.1 p.2.2 q.2.2 hs1_0 t1 t0 t2 e0.1 t3 e1.1 s4_0)
      hg.planeZ p.2.2 p.1 r.1 q.2.1 r.2.1 hs3_0 t3 hs1_4 hs4_0) (fun t3 =>
      let hs4_0 : P (r.1,p.2.1,p.2.2) := Classical.byContradiction (fun s4_0 => deny e1 hs1_6 hs1_5 hs1_4 hs1_3 s4_0 hs2_0 t3)
      hg.planeX r.1 p.2.1 r.2.1 p.2.2 q.2.2 hs4_0 e1.1 hs2_0 t3)) (fun t2 =>
      let hs3_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s3_0 => deny e0 hs1_6 hs1_5 s3_0 hs2_1 hs1_2 hs1_1 t2)
      hg.planeY q.2.1 p.1 q.1 p.2.2 q.2.2 hs3_0 e0.1 hs2_1 t2))) (fun t0 =>
      let hs1_0 : P (r.1,q.2.1,q.2.2) := Classical.byContradiction (fun s1_0 => hg.planeZ q.2.2 q.1 r.1 q.2.1 r.2.1 e0.1 e1.1 t0 s1_0)
      let hs1_1 : ¬P (r.1,q.2.1,p.2.2) := (fun s1_1 => erased5 e3 hs1_0 s1_1)
      let hs1_2 : ¬P (r.1,p.2.1,q.2.2) := (fun s1_2 => erased4 e3 hs1_0 s1_2)
      let hs1_3 : ¬P (r.1,p.2.1,p.2.2) := (fun s1_3 => erased3 e3 hs1_0 s1_3)
      let hs1_4 : ¬P (p.1,q.2.1,q.2.2) := (fun s1_4 => erased2 e3 hs1_0 s1_4)
      let hs1_5 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_5 => erased1 e3 hs1_0 s1_5)
      let hs1_6 : ¬P (p.1,p.2.1,q.2.2) := (fun s1_6 => erased0 e3 hs1_0 s1_6)
      let hs1_7 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_7 => lost e3 hs1_0 s1_7)
      let hs1_8 : ¬P (q.1,p.2.1,q.2.2) := (fun s1_8 => hg.planeZ q.2.2 q.1 r.1 p.2.1 r.2.1 s1_8 e1.1 t0 hs1_2)
      let hs1_9 : ¬P (p.1,r.2.1,q.2.2) := (fun s1_9 => hg.planeZ q.2.2 p.1 q.1 r.2.1 q.2.1 s1_9 e0.1 hs1_4 t0)
      Classical.byCases (p := P (q.1,q.2.1,p.2.2)) (fun t1 =>
      let hs2_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => hg.planeZ p.2.2 p.1 q.1 p.2.1 q.2.1 hs1_7 t1 hs1_5 s2_0)
      Classical.byCases (p := P (r.1,r.2.1,p.2.2)) (fun t2 =>
      let hs3_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s3_0 => hg.dual q.1 r.1 r.2.1 q.2.1 q.2.2 p.2.2 t0 hs1_1 s3_0 e0.1 t1 e1.1 t2 hs1_0)
      hg.planeZ p.2.2 q.1 r.1 p.2.1 r.2.1 hs2_0 t2 hs3_0 hs1_3) (fun t2 =>
      let hs3_0 : P (p.1,r.2.1,p.2.2) := Classical.byContradiction (fun s3_0 => deny e1 hs1_7 hs1_6 s3_0 hs1_9 hs1_3 hs1_2 t2)
      hg.planeY r.2.1 p.1 r.1 p.2.2 q.2.2 hs3_0 e1.1 hs1_9 t2)) (fun t1 =>
      let hs2_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s2_0 => deny e0 hs1_7 hs1_6 hs1_5 hs1_4 s2_0 hs1_8 t1)
      hg.planeX q.1 p.2.1 q.2.1 p.2.2 q.2.2 hs2_0 e0.1 hs1_8 t1))
  · intro x a y b z c e0 e1 e2 e3 e4 e5 e6 e7
    let q : Cell X Y Z := (x,y,z)
    let r : Cell X Y Z := (a,b,c)
    exact
      Classical.byCases (p := P (q.1,q.2.1,q.2.2)) (fun t0 =>
      let hs1_0 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_0 => erased5 e0 t0 s1_0)
      let hs1_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s1_1 => erased4 e0 t0 s1_1)
      let hs1_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_2 => erased3 e0 t0 s1_2)
      let hs1_3 : ¬P (p.1,q.2.1,q.2.2) := (fun s1_3 => erased2 e0 t0 s1_3)
      let hs1_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_4 => erased1 e0 t0 s1_4)
      let hs1_5 : ¬P (p.1,p.2.1,q.2.2) := (fun s1_5 => erased0 e0 t0 s1_5)
      let hs1_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_6 => lost e0 t0 s1_6)
      Classical.byCases (p := P (r.1,r.2.1,r.2.2)) (fun t1 =>
      let hs2_1 : ¬P (r.1,p.2.1,r.2.2) := (fun s2_1 => erased4 e1 t1 s2_1)
      let hs2_2 : ¬P (r.1,p.2.1,p.2.2) := (fun s2_2 => erased3 e1 t1 s2_2)
      let hs2_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s2_5 => erased0 e1 t1 s2_5)
      let hs2_6 : ¬P (r.1,q.2.1,p.2.2) := (fun s2_6 => hg.planeZ p.2.2 p.1 r.1 p.2.1 q.2.1 hs1_6 s2_6 hs1_4 hs2_2)
      let hs2_7 : P (p.1,q.2.1,r.2.2) := Classical.byContradiction (fun s2_7 => deny e6 hs1_6 hs2_5 hs1_4 s2_7 hs2_2 hs2_1 hs2_6)
      hg.planeX p.1 p.2.1 q.2.1 p.2.2 r.2.2 hs1_6 hs2_7 hs2_5 hs1_4) (fun t1 =>
      Classical.byCases (p := P (p.1,q.2.1,r.2.2)) (fun t2 =>
      Classical.byCases (p := P (p.1,r.2.1,r.2.2)) (fun t3 =>
      let hs4_0 : P (p.1,r.2.1,q.2.2) := Classical.byContradiction (fun s4_0 => hg.planeY r.2.1 p.1 r.1 r.2.2 q.2.2 t3 e7.1 s4_0 t1)
      hg.dual p.1 r.1 q.2.1 r.2.1 q.2.2 r.2.2 hs1_3 t1 t2 hs4_0 t3 e5.1 e6.1 e7.1) (fun t3 =>
      let hs4_0 : ¬P (p.1,r.2.1,q.2.2) := (fun s4_0 => hg.planeX p.1 q.2.1 r.2.1 r.2.2 q.2.2 t2 s4_0 hs1_3 t3)
      let hs4_1 : ¬P (p.1,r.2.1,p.2.2) := (fun s4_1 => hg.planeX p.1 q.2.1 r.2.1 r.2.2 p.2.2 t2 s4_1 hs1_4 t3)
      let hs4_2 : P (q.1,r.2.1,p.2.2) := Classical.byContradiction (fun s4_2 => deny e3 hs1_6 hs1_5 hs4_1 hs4_0 hs1_2 hs1_1 s4_2)
      hg.planeZ p.2.2 p.1 q.1 p.2.1 r.2.1 hs1_6 hs4_2 hs4_1 hs1_2)) (fun t2 =>
      Classical.byCases (p := P (p.1,p.2.1,r.2.2)) (fun t3 =>
      let hs4_0 : P (r.1,p.2.1,r.2.2) := Classical.byContradiction (fun s4_0 => hg.planeZ r.2.2 p.1 r.1 p.2.1 q.2.1 t3 e6.1 t2 s4_0)
      let hs4_1 : P (r.1,p.2.1,q.2.2) := Classical.byContradiction (fun s4_1 => hg.planeX r.1 p.2.1 r.2.1 r.2.2 q.2.2 hs4_0 e7.1 s4_1 t1)
      let hs4_2 : P (q.1,p.2.1,r.2.2) := Classical.byContradiction (fun s4_2 => hg.planeZ r.2.2 q.1 r.1 r.2.1 p.2.1 e4.1 hs4_0 s4_2 t1)
      hg.dual q.1 r.1 p.2.1 r.2.1 q.2.2 r.2.2 hs1_1 t1 hs4_2 e3.1 e4.1 hs4_1 hs4_0 e7.1) (fun t3 =>
      let hs4_0 : P (q.1,p.2.1,r.2.2) := Classical.byContradiction (fun s4_0 => deny e2 hs1_6 t3 hs1_4 t2 hs1_2 s4_0 hs1_0)
      hg.planeY p.2.1 p.1 q.1 p.2.2 r.2.2 hs1_6 hs4_0 t3 hs1_2)))) (fun t0 =>
      let hs1_0 : P (r.1,r.2.1,r.2.2) := Classical.byContradiction (fun s1_0 => hg.dual q.1 r.1 q.2.1 r.2.1 q.2.2 r.2.2 t0 s1_0 e2.1 e3.1 e4.1 e5.1 e6.1 e7.1)
      let hs1_1 : ¬P (r.1,r.2.1,p.2.2) := (fun s1_1 => erased5 e1 hs1_0 s1_1)
      let hs1_2 : ¬P (r.1,p.2.1,r.2.2) := (fun s1_2 => erased4 e1 hs1_0 s1_2)
      let hs1_3 : ¬P (r.1,p.2.1,p.2.2) := (fun s1_3 => erased3 e1 hs1_0 s1_3)
      let hs1_4 : ¬P (p.1,r.2.1,r.2.2) := (fun s1_4 => erased2 e1 hs1_0 s1_4)
      let hs1_5 : ¬P (p.1,r.2.1,p.2.2) := (fun s1_5 => erased1 e1 hs1_0 s1_5)
      let hs1_6 : ¬P (p.1,p.2.1,r.2.2) := (fun s1_6 => erased0 e1 hs1_0 s1_6)
      let hs1_7 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_7 => lost e1 hs1_0 s1_7)
      Classical.byCases (p := P (p.1,q.2.1,r.2.2)) (fun t1 =>
      Classical.byCases (p := P (p.1,q.2.1,q.2.2)) (fun t2 =>
      let hs3_0 : ¬P (p.1,r.2.1,q.2.2) := (fun s3_0 => hg.dual p.1 q.1 r.2.1 q.2.1 r.2.2 q.2.2 hs1_4 t0 s3_0 t1 t2 e4.1 e3.1 e2.1)
      hg.planeZ q.2.2 p.1 q.1 q.2.1 r.2.1 t2 e3.1 hs3_0 t0) (fun t2 =>
      let hs3_0 : ¬P (p.1,r.2.1,q.2.2) := (fun s3_0 => hg.planeX p.1 q.2.1 r.2.1 r.2.2 q.2.2 t1 s3_0 t2 hs1_4)
      let hs3_2 : ¬P (p.1,p.2.1,q.2.2) := (fun s3_2 => hg.planeX p.1 p.2.1 q.2.1 q.2.2 r.2.2 s3_2 t1 hs1_6 t2)
      let hs3_3 : P (r.1,p.2.1,q.2.2) := Classical.byContradiction (fun s3_3 => deny e7 hs1_7 hs3_2 hs1_5 hs3_0 hs1_3 s3_3 hs1_1)
      hg.planeY p.2.1 p.1 r.1 p.2.2 q.2.2 hs1_7 hs3_3 hs3_2 hs1_3)) (fun t1 =>
      Classical.byCases (p := P (p.1,q.2.1,p.2.2)) (fun t2 =>
      let hs3_0 : P (r.1,q.2.1,p.2.2) := Classical.byContradiction (fun s3_0 => hg.planeY q.2.1 p.1 r.1 p.2.2 r.2.2 t2 e6.1 t1 s3_0)
      let hs3_1 : P (q.1,q.2.1,p.2.2) := Classical.byContradiction (fun s3_1 => hg.planeY q.2.1 p.1 q.1 p.2.2 r.2.2 t2 e2.1 t1 s3_1)
      let hs3_2 : ¬P (q.1,r.2.1,p.2.2) := (fun s3_2 => hg.dual q.1 r.1 q.2.1 r.2.1 q.2.2 p.2.2 t0 hs1_1 hs3_1 e3.1 s3_2 e5.1 hs3_0 e7.1)
      hg.planeX q.1 q.2.1 r.2.1 p.2.2 q.2.2 hs3_1 e3.1 t0 hs3_2) (fun t2 =>
      let hs3_0 : P (r.1,q.2.1,p.2.2) := Classical.byContradiction (fun s3_0 => deny e6 hs1_7 hs1_6 t2 t1 hs1_3 hs1_2 s3_0)
      hg.planeZ p.2.2 p.1 r.1 p.2.1 q.2.1 hs1_7 hs3_0 t2 hs1_3)))

/-- Every newly created opponent pair lies on an induced nine-cycle.
    Six possible orientations suffice, with no label distinctness hypothesis. -/
theorem new_pair (hg : Good P) (p q r : Cell X Y Z)
    (h : Opp (cut P p) q r) (hn : ¬Opp P q r) :
    Nine P p q r ∨
    Nine P p r q ∨
    Nine (turn P) (spin p) (spin q) (spin r) ∨
    Nine (turn P) (spin p) (spin r) (spin q) ∨
    Nine (turn (turn P)) (spin (spin p)) (spin (spin q)) (spin (spin r)) ∨
    Nine (turn (turn P)) (spin (spin p)) (spin (spin r)) (spin (spin q)) := by
  rcases h with ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩
  have prior (a : ¬ P (q.1,q.2.1,r.2.2)) (b : ¬ P (q.1,r.2.1,q.2.2))
      (c : ¬ P (q.1,r.2.1,r.2.2)) (d : ¬ P (r.1,q.2.1,q.2.2))
      (e : ¬ P (r.1,q.2.1,r.2.2)) (f : ¬ P (r.1,r.2.1,q.2.2)) :
      False := hn ⟨e0.1,e1.1,a,b,c,d,e,f⟩
  by_contra! nh
  rcases nh with ⟨n0,n1,n2,n3,n4,n5⟩
  have avoid0 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (p.1,p.2.1,q.2.2))
      (a2 : P (p.1,p.2.1,r.2.2))
      (a3 : ¬P (p.1,q.2.1,p.2.2))
      (a4 : ¬P (p.1,q.2.1,q.2.2))
      (a5 : ¬P (p.1,q.2.1,r.2.2))
      (a6 : ¬P (p.1,r.2.1,p.2.2))
      (a7 : ¬P (p.1,r.2.1,q.2.2))
      (a8 : P (p.1,r.2.1,r.2.2))
      (a9 : P (q.1,p.2.1,p.2.2))
      (a10 : ¬P (q.1,p.2.1,q.2.2))
      (a11 : ¬P (q.1,p.2.1,r.2.2))
      (a12 : P (q.1,q.2.1,p.2.2))
      (a13 : P (q.1,q.2.1,q.2.2))
      (a14 : ¬P (q.1,q.2.1,r.2.2))
      (a15 : ¬P (q.1,r.2.1,p.2.2))
      (a16 : ¬P (q.1,r.2.1,q.2.2))
      (a17 : ¬P (q.1,r.2.1,r.2.2))
      (a18 : ¬P (r.1,p.2.1,p.2.2))
      (a19 : ¬P (r.1,p.2.1,q.2.2))
      (a20 : ¬P (r.1,p.2.1,r.2.2))
      (a21 : ¬P (r.1,q.2.1,p.2.2))
      (a22 : P (r.1,q.2.1,q.2.2))
      (a23 : ¬P (r.1,q.2.1,r.2.2))
      (a24 : ¬P (r.1,r.2.1,p.2.2))
      (a25 : P (r.1,r.2.1,q.2.2))
      (a26 : P (r.1,r.2.1,r.2.2)) : False :=
    n0 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  have avoid1 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (p.1,p.2.1,r.2.2))
      (a2 : P (p.1,p.2.1,q.2.2))
      (a3 : ¬P (p.1,r.2.1,p.2.2))
      (a4 : ¬P (p.1,r.2.1,r.2.2))
      (a5 : ¬P (p.1,r.2.1,q.2.2))
      (a6 : ¬P (p.1,q.2.1,p.2.2))
      (a7 : ¬P (p.1,q.2.1,r.2.2))
      (a8 : P (p.1,q.2.1,q.2.2))
      (a9 : P (r.1,p.2.1,p.2.2))
      (a10 : ¬P (r.1,p.2.1,r.2.2))
      (a11 : ¬P (r.1,p.2.1,q.2.2))
      (a12 : P (r.1,r.2.1,p.2.2))
      (a13 : P (r.1,r.2.1,r.2.2))
      (a14 : ¬P (r.1,r.2.1,q.2.2))
      (a15 : ¬P (r.1,q.2.1,p.2.2))
      (a16 : ¬P (r.1,q.2.1,r.2.2))
      (a17 : ¬P (r.1,q.2.1,q.2.2))
      (a18 : ¬P (q.1,p.2.1,p.2.2))
      (a19 : ¬P (q.1,p.2.1,r.2.2))
      (a20 : ¬P (q.1,p.2.1,q.2.2))
      (a21 : ¬P (q.1,r.2.1,p.2.2))
      (a22 : P (q.1,r.2.1,r.2.2))
      (a23 : ¬P (q.1,r.2.1,q.2.2))
      (a24 : ¬P (q.1,q.2.1,p.2.2))
      (a25 : P (q.1,q.2.1,r.2.2))
      (a26 : P (q.1,q.2.1,q.2.2)) : False :=
    n1 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  have avoid2 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (q.1,p.2.1,p.2.2))
      (a2 : P (r.1,p.2.1,p.2.2))
      (a3 : ¬P (p.1,p.2.1,q.2.2))
      (a4 : ¬P (q.1,p.2.1,q.2.2))
      (a5 : ¬P (r.1,p.2.1,q.2.2))
      (a6 : ¬P (p.1,p.2.1,r.2.2))
      (a7 : ¬P (q.1,p.2.1,r.2.2))
      (a8 : P (r.1,p.2.1,r.2.2))
      (a9 : P (p.1,q.2.1,p.2.2))
      (a10 : ¬P (q.1,q.2.1,p.2.2))
      (a11 : ¬P (r.1,q.2.1,p.2.2))
      (a12 : P (p.1,q.2.1,q.2.2))
      (a13 : P (q.1,q.2.1,q.2.2))
      (a14 : ¬P (r.1,q.2.1,q.2.2))
      (a15 : ¬P (p.1,q.2.1,r.2.2))
      (a16 : ¬P (q.1,q.2.1,r.2.2))
      (a17 : ¬P (r.1,q.2.1,r.2.2))
      (a18 : ¬P (p.1,r.2.1,p.2.2))
      (a19 : ¬P (q.1,r.2.1,p.2.2))
      (a20 : ¬P (r.1,r.2.1,p.2.2))
      (a21 : ¬P (p.1,r.2.1,q.2.2))
      (a22 : P (q.1,r.2.1,q.2.2))
      (a23 : ¬P (r.1,r.2.1,q.2.2))
      (a24 : ¬P (p.1,r.2.1,r.2.2))
      (a25 : P (q.1,r.2.1,r.2.2))
      (a26 : P (r.1,r.2.1,r.2.2)) : False :=
    n2 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  have avoid3 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (r.1,p.2.1,p.2.2))
      (a2 : P (q.1,p.2.1,p.2.2))
      (a3 : ¬P (p.1,p.2.1,r.2.2))
      (a4 : ¬P (r.1,p.2.1,r.2.2))
      (a5 : ¬P (q.1,p.2.1,r.2.2))
      (a6 : ¬P (p.1,p.2.1,q.2.2))
      (a7 : ¬P (r.1,p.2.1,q.2.2))
      (a8 : P (q.1,p.2.1,q.2.2))
      (a9 : P (p.1,r.2.1,p.2.2))
      (a10 : ¬P (r.1,r.2.1,p.2.2))
      (a11 : ¬P (q.1,r.2.1,p.2.2))
      (a12 : P (p.1,r.2.1,r.2.2))
      (a13 : P (r.1,r.2.1,r.2.2))
      (a14 : ¬P (q.1,r.2.1,r.2.2))
      (a15 : ¬P (p.1,r.2.1,q.2.2))
      (a16 : ¬P (r.1,r.2.1,q.2.2))
      (a17 : ¬P (q.1,r.2.1,q.2.2))
      (a18 : ¬P (p.1,q.2.1,p.2.2))
      (a19 : ¬P (r.1,q.2.1,p.2.2))
      (a20 : ¬P (q.1,q.2.1,p.2.2))
      (a21 : ¬P (p.1,q.2.1,r.2.2))
      (a22 : P (r.1,q.2.1,r.2.2))
      (a23 : ¬P (q.1,q.2.1,r.2.2))
      (a24 : ¬P (p.1,q.2.1,q.2.2))
      (a25 : P (r.1,q.2.1,q.2.2))
      (a26 : P (q.1,q.2.1,q.2.2)) : False :=
    n3 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  have avoid4 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (p.1,q.2.1,p.2.2))
      (a2 : P (p.1,r.2.1,p.2.2))
      (a3 : ¬P (q.1,p.2.1,p.2.2))
      (a4 : ¬P (q.1,q.2.1,p.2.2))
      (a5 : ¬P (q.1,r.2.1,p.2.2))
      (a6 : ¬P (r.1,p.2.1,p.2.2))
      (a7 : ¬P (r.1,q.2.1,p.2.2))
      (a8 : P (r.1,r.2.1,p.2.2))
      (a9 : P (p.1,p.2.1,q.2.2))
      (a10 : ¬P (p.1,q.2.1,q.2.2))
      (a11 : ¬P (p.1,r.2.1,q.2.2))
      (a12 : P (q.1,p.2.1,q.2.2))
      (a13 : P (q.1,q.2.1,q.2.2))
      (a14 : ¬P (q.1,r.2.1,q.2.2))
      (a15 : ¬P (r.1,p.2.1,q.2.2))
      (a16 : ¬P (r.1,q.2.1,q.2.2))
      (a17 : ¬P (r.1,r.2.1,q.2.2))
      (a18 : ¬P (p.1,p.2.1,r.2.2))
      (a19 : ¬P (p.1,q.2.1,r.2.2))
      (a20 : ¬P (p.1,r.2.1,r.2.2))
      (a21 : ¬P (q.1,p.2.1,r.2.2))
      (a22 : P (q.1,q.2.1,r.2.2))
      (a23 : ¬P (q.1,r.2.1,r.2.2))
      (a24 : ¬P (r.1,p.2.1,r.2.2))
      (a25 : P (r.1,q.2.1,r.2.2))
      (a26 : P (r.1,r.2.1,r.2.2)) : False :=
    n4 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  have avoid5 (a0 : P (p.1,p.2.1,p.2.2))
      (a1 : ¬P (p.1,r.2.1,p.2.2))
      (a2 : P (p.1,q.2.1,p.2.2))
      (a3 : ¬P (r.1,p.2.1,p.2.2))
      (a4 : ¬P (r.1,r.2.1,p.2.2))
      (a5 : ¬P (r.1,q.2.1,p.2.2))
      (a6 : ¬P (q.1,p.2.1,p.2.2))
      (a7 : ¬P (q.1,r.2.1,p.2.2))
      (a8 : P (q.1,q.2.1,p.2.2))
      (a9 : P (p.1,p.2.1,r.2.2))
      (a10 : ¬P (p.1,r.2.1,r.2.2))
      (a11 : ¬P (p.1,q.2.1,r.2.2))
      (a12 : P (r.1,p.2.1,r.2.2))
      (a13 : P (r.1,r.2.1,r.2.2))
      (a14 : ¬P (r.1,q.2.1,r.2.2))
      (a15 : ¬P (q.1,p.2.1,r.2.2))
      (a16 : ¬P (q.1,r.2.1,r.2.2))
      (a17 : ¬P (q.1,q.2.1,r.2.2))
      (a18 : ¬P (p.1,p.2.1,q.2.2))
      (a19 : ¬P (p.1,r.2.1,q.2.2))
      (a20 : ¬P (p.1,q.2.1,q.2.2))
      (a21 : ¬P (r.1,p.2.1,q.2.2))
      (a22 : P (r.1,r.2.1,q.2.2))
      (a23 : ¬P (r.1,q.2.1,q.2.2))
      (a24 : ¬P (q.1,p.2.1,q.2.2))
      (a25 : P (q.1,r.2.1,q.2.2))
      (a26 : P (q.1,q.2.1,q.2.2)) : False :=
    n5 ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26⟩
  exact
    Classical.byCases (p := P (q.1,q.2.1,r.2.2)) (fun t0 =>
    let hs1_0 : ¬P (q.1,q.2.1,p.2.2) := (fun s1_0 => erased5 e2 t0 s1_0)
    let hs1_1 : ¬P (q.1,p.2.1,r.2.2) := (fun s1_1 => erased4 e2 t0 s1_1)
    let hs1_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s1_2 => erased3 e2 t0 s1_2)
    let hs1_3 : ¬P (p.1,q.2.1,r.2.2) := (fun s1_3 => erased2 e2 t0 s1_3)
    let hs1_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s1_4 => erased1 e2 t0 s1_4)
    let hs1_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s1_5 => erased0 e2 t0 s1_5)
    let hs1_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s1_6 => lost e2 t0 s1_6)
    Classical.byCases (p := P (q.1,r.2.1,r.2.2)) (fun t1 =>
    let hs2_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s2_0 => erased5 e4 t1 s2_0)
    let hs2_1 : ¬P (p.1,r.2.1,r.2.2) := (fun s2_1 => erased2 e4 t1 s2_1)
    let hs2_2 : ¬P (p.1,r.2.1,p.2.2) := (fun s2_2 => erased1 e4 t1 s2_2)
    Classical.byCases (p := P (p.1,p.2.1,q.2.2)) (fun t2 =>
    let hs3_0 : ¬P (r.1,r.2.1,q.2.2) := (fun s3_0 => erased0 e7 s3_0 t2)
    let hs3_1 : ¬P (r.1,q.2.1,q.2.2) := (fun s3_1 => erased0 e5 s3_1 t2)
    let hs3_2 : ¬P (q.1,r.2.1,q.2.2) := (fun s3_2 => erased0 e3 s3_2 t2)
    let hs3_3 : ¬P (r.1,q.2.1,p.2.2) := (fun s3_3 => hg.planeY q.2.1 q.1 r.1 q.2.2 p.2.2 e0.1 s3_3 hs1_0 hs3_1)
    let hs3_4 : ¬P (q.1,p.2.1,q.2.2) := (fun s3_4 => hg.planeX q.1 p.2.1 r.2.1 q.2.2 r.2.2 s3_4 t1 hs1_1 hs3_2)
    let hs3_5 : ¬P (r.1,p.2.1,q.2.2) := (fun s3_5 => hg.planeZ q.2.2 q.1 r.1 q.2.1 p.2.1 e0.1 s3_5 hs3_4 hs3_1)
    let hs3_6 : ¬P (p.1,r.2.1,q.2.2) := (fun s3_6 => hg.planeY r.2.1 p.1 r.1 q.2.2 r.2.2 s3_6 e1.1 hs2_1 hs3_0)
    let hs3_7 : ¬P (r.1,p.2.1,r.2.2) := (fun s3_7 => hg.planeY p.2.1 p.1 r.1 q.2.2 r.2.2 t2 s3_7 hs1_5 hs3_5)
    let hs3_8 : P (p.1,q.2.1,q.2.2) := Classical.byContradiction (fun s3_8 => hg.planeZ q.2.2 p.1 q.1 p.2.1 q.2.1 t2 e0.1 s3_8 hs3_4)
    let hs3_9 : ¬P (r.1,q.2.1,r.2.2) := (fun s3_9 => hg.planeY q.2.1 p.1 r.1 q.2.2 r.2.2 hs3_8 s3_9 hs1_3 hs3_1)
    Classical.byCases (p := P (r.1,r.2.1,p.2.2)) (fun t3 =>
    let hs4_0 : ¬P (r.1,p.2.1,p.2.2) := (fun s4_0 => avoid1 hs1_6 hs1_5 t2 hs2_2 hs2_1 hs3_6 hs1_4 hs1_3 hs3_8 s4_0 hs3_7 hs3_5 t3 e1.1 hs3_0 hs3_3 hs3_9 hs3_1 hs1_2 hs1_1 hs3_4 hs2_0 t1 hs3_2 hs1_0 t0 e0.1)
    hg.planeZ p.2.2 p.1 r.1 p.2.1 r.2.1 hs1_6 t3 hs2_2 hs4_0) (fun t3 =>
    let hs4_0 : P (r.1,p.2.1,p.2.2) := Classical.byContradiction (fun s4_0 => deny e1 hs1_6 hs1_5 hs2_2 hs2_1 s4_0 hs3_7 t3)
    hg.planeX r.1 p.2.1 r.2.1 p.2.2 r.2.2 hs4_0 e1.1 hs3_7 t3)) (fun t2 =>
    let hs3_0 : ¬P (q.1,p.2.1,q.2.2) := (fun s3_0 => hg.planeY p.2.1 p.1 q.1 p.2.2 q.2.2 hs1_6 s3_0 t2 hs1_2)
    let hs3_1 : P (p.1,q.2.1,q.2.2) := Classical.byContradiction (fun s3_1 => deny e0 hs1_6 t2 hs1_4 s3_1 hs1_2 hs3_0 hs1_0)
    hg.planeX p.1 p.2.1 q.2.1 p.2.2 q.2.2 hs1_6 hs3_1 t2 hs1_4)) (fun t1 =>
    let hs2_0 : P (r.1,q.2.1,r.2.2) := Classical.byContradiction (fun s2_0 => hg.planeZ r.2.2 q.1 r.1 q.2.1 r.2.1 t0 e1.1 t1 s2_0)
    let hs2_1 : ¬P (r.1,q.2.1,p.2.2) := (fun s2_1 => erased5 e6 hs2_0 s2_1)
    let hs2_2 : ¬P (r.1,p.2.1,r.2.2) := (fun s2_2 => erased4 e6 hs2_0 s2_2)
    let hs2_3 : ¬P (r.1,p.2.1,p.2.2) := (fun s2_3 => erased3 e6 hs2_0 s2_3)
    let hs2_4 : ¬P (q.1,r.2.1,p.2.2) := (fun s2_4 => hg.planeX q.1 q.2.1 r.2.1 r.2.2 p.2.2 t0 s2_4 hs1_0 t1)
    let hs2_5 : ¬P (p.1,r.2.1,r.2.2) := (fun s2_5 => hg.planeZ r.2.2 p.1 q.1 r.2.1 q.2.1 s2_5 t0 hs1_3 t1)
    Classical.byCases (p := P (r.1,r.2.1,q.2.2)) (fun t2 =>
    let hs3_0 : ¬P (r.1,r.2.1,p.2.2) := (fun s3_0 => erased5 e7 t2 s3_0)
    let hs3_3 : ¬P (p.1,r.2.1,p.2.2) := (fun s3_3 => erased1 e7 t2 s3_3)
    deny e1 hs1_6 hs1_5 hs3_3 hs2_5 hs2_3 hs2_2 hs3_0) (fun t2 =>
    let hs3_0 : ¬P (r.1,p.2.1,q.2.2) := (fun s3_0 => hg.planeX r.1 p.2.1 r.2.1 q.2.2 r.2.2 s3_0 e1.1 hs2_2 t2)
    let hs3_1 : ¬P (q.1,r.2.1,q.2.2) := (fun s3_1 => hg.planeY r.2.1 q.1 r.1 q.2.2 r.2.2 s3_1 e1.1 t1 t2)
    let hs3_2 : ¬P (p.1,r.2.1,q.2.2) := (fun s3_2 => hg.planeY r.2.1 p.1 r.1 q.2.2 r.2.2 s3_2 e1.1 hs2_5 t2)
    Classical.byCases (p := P (p.1,q.2.1,q.2.2)) (fun t3 =>
    let hs4_0 : ¬P (r.1,q.2.1,q.2.2) := (fun s4_0 => erased2 e5 s4_0 t3)
    hg.planeY q.2.1 p.1 r.1 q.2.2 r.2.2 t3 hs2_0 hs1_3 hs4_0) (fun t3 =>
    Classical.byCases (p := P (p.1,p.2.1,q.2.2)) (fun t4 =>
    let hs5_0 : ¬P (r.1,q.2.1,q.2.2) := (fun s5_0 => erased0 e5 s5_0 t4)
    let hs5_1 : P (q.1,p.2.1,q.2.2) := Classical.byContradiction (fun s5_1 => hg.planeZ q.2.2 p.1 q.1 p.2.1 q.2.1 t4 e0.1 t3 s5_1)
    Classical.byCases (p := P (r.1,r.2.1,p.2.2)) (fun t5 =>
    let hs6_0 : ¬P (p.1,r.2.1,p.2.2) := (fun s6_0 => avoid4 hs1_6 hs1_4 s6_0 hs1_2 hs1_0 hs2_4 hs2_3 hs2_1 t5 t4 t3 hs3_2 hs5_1 e0.1 hs3_1 hs3_0 hs5_0 t2 hs1_5 hs1_3 hs2_5 hs1_1 t0 t1 hs2_2 hs2_0 e1.1)
    hg.planeZ p.2.2 p.1 r.1 p.2.1 r.2.1 hs1_6 t5 hs6_0 hs2_3) (fun t5 =>
    let hs6_0 : P (p.1,r.2.1,p.2.2) := Classical.byContradiction (fun s6_0 => deny e1 hs1_6 hs1_5 s6_0 hs2_5 hs2_3 hs2_2 t5)
    hg.planeY r.2.1 p.1 r.1 p.2.2 r.2.2 hs6_0 e1.1 hs2_5 t5)) (fun t4 =>
    let hs5_0 : P (q.1,p.2.1,q.2.2) := Classical.byContradiction (fun s5_0 => deny e0 hs1_6 t4 hs1_4 t3 hs1_2 s5_0 hs1_0)
    hg.planeY p.2.1 p.1 q.1 p.2.2 q.2.2 hs1_6 hs5_0 t4 hs1_2))))) (fun t0 =>
    Classical.byCases (p := P (q.1,r.2.1,r.2.2)) (fun t1 =>
    let hs2_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s2_0 => erased5 e4 t1 s2_0)
    let hs2_1 : ¬P (q.1,p.2.1,r.2.2) := (fun s2_1 => erased4 e4 t1 s2_1)
    let hs2_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s2_2 => erased3 e4 t1 s2_2)
    let hs2_3 : ¬P (p.1,r.2.1,r.2.2) := (fun s2_3 => erased2 e4 t1 s2_3)
    let hs2_4 : ¬P (p.1,r.2.1,p.2.2) := (fun s2_4 => erased1 e4 t1 s2_4)
    let hs2_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s2_5 => erased0 e4 t1 s2_5)
    let hs2_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s2_6 => lost e4 t1 s2_6)
    let hs2_7 : P (q.1,r.2.1,q.2.2) := Classical.byContradiction (fun s2_7 => hg.planeX q.1 q.2.1 r.2.1 q.2.2 r.2.2 e0.1 t1 t0 s2_7)
    let hs2_8 : ¬P (q.1,p.2.1,q.2.2) := (fun s2_8 => erased4 e3 hs2_7 s2_8)
    let hs2_9 : ¬P (p.1,r.2.1,q.2.2) := (fun s2_9 => erased2 e3 hs2_7 s2_9)
    let hs2_10 : ¬P (p.1,p.2.1,q.2.2) := (fun s2_10 => erased0 e3 hs2_7 s2_10)
    let hs2_11 : ¬P (q.1,q.2.1,p.2.2) := (fun s2_11 => hg.planeX q.1 q.2.1 r.2.1 p.2.2 r.2.2 s2_11 t1 t0 hs2_0)
    let hs2_12 : ¬P (p.1,q.2.1,r.2.2) := (fun s2_12 => hg.planeZ r.2.2 p.1 q.1 q.2.1 r.2.1 s2_12 t1 hs2_3 t0)
    Classical.byCases (p := P (r.1,q.2.1,q.2.2)) (fun t2 =>
    let hs3_3 : ¬P (p.1,q.2.1,q.2.2) := (fun s3_3 => erased2 e5 t2 s3_3)
    let hs3_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s3_4 => erased1 e5 t2 s3_4)
    deny e0 hs2_6 hs2_10 hs3_4 hs3_3 hs2_2 hs2_8 hs2_11) (fun t2 =>
    let hs3_0 : ¬P (r.1,q.2.1,r.2.2) := (fun s3_0 => hg.planeY q.2.1 q.1 r.1 q.2.2 r.2.2 e0.1 s3_0 t0 t2)
    let hs3_1 : ¬P (r.1,q.2.1,p.2.2) := (fun s3_1 => hg.planeY q.2.1 q.1 r.1 q.2.2 p.2.2 e0.1 s3_1 hs2_11 t2)
    let hs3_2 : ¬P (r.1,p.2.1,q.2.2) := (fun s3_2 => hg.planeZ q.2.2 q.1 r.1 q.2.1 p.2.1 e0.1 s3_2 hs2_8 t2)
    Classical.byCases (p := P (p.1,q.2.1,q.2.2)) (fun t3 =>
    let hs4_0 : ¬P (r.1,r.2.1,q.2.2) := (fun s4_0 => hg.planeZ q.2.2 p.1 r.1 q.2.1 r.2.1 t3 s4_0 hs2_9 t2)
    let hs4_1 : ¬P (r.1,r.2.1,p.2.2) := (fun s4_1 => hg.planeY r.2.1 q.1 r.1 q.2.2 p.2.2 hs2_7 s4_1 hs2_0 hs4_0)
    let hs4_2 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s4_2 => hg.planeX p.1 p.2.1 q.2.1 p.2.2 q.2.2 hs2_6 t3 hs2_10 s4_2)
    Classical.byCases (p := P (r.1,p.2.1,r.2.2)) (fun t4 =>
    let hs5_0 : ¬P (r.1,p.2.1,p.2.2) := (fun s5_0 => avoid2 hs2_6 hs2_2 s5_0 hs2_10 hs2_8 hs3_2 hs2_5 hs2_1 t4 hs4_2 hs2_11 hs3_1 t3 e0.1 t2 hs2_12 t0 hs3_0 hs2_4 hs2_0 hs4_1 hs2_9 hs2_7 hs4_0 hs2_3 t1 e1.1)
    hg.planeY p.2.1 p.1 r.1 p.2.2 r.2.2 hs2_6 t4 hs2_5 hs5_0) (fun t4 =>
    let hs5_0 : P (r.1,p.2.1,p.2.2) := Classical.byContradiction (fun s5_0 => deny e1 hs2_6 hs2_5 hs2_4 hs2_3 s5_0 t4 hs4_1)
    hg.planeX r.1 p.2.1 r.2.1 p.2.2 r.2.2 hs5_0 e1.1 t4 hs4_1)) (fun t3 =>
    let hs4_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s4_0 => deny e0 hs2_6 hs2_10 s4_0 t3 hs2_2 hs2_8 hs2_11)
    hg.planeY q.2.1 p.1 q.1 p.2.2 q.2.2 hs4_0 e0.1 t3 hs2_11))) (fun t1 =>
    Classical.byCases (p := P (r.1,q.2.1,r.2.2)) (fun t2 =>
    let hs3_0 : ¬P (r.1,q.2.1,p.2.2) := (fun s3_0 => erased5 e6 t2 s3_0)
    let hs3_1 : ¬P (r.1,p.2.1,r.2.2) := (fun s3_1 => erased4 e6 t2 s3_1)
    let hs3_2 : ¬P (r.1,p.2.1,p.2.2) := (fun s3_2 => erased3 e6 t2 s3_2)
    let hs3_3 : ¬P (p.1,q.2.1,r.2.2) := (fun s3_3 => erased2 e6 t2 s3_3)
    let hs3_4 : ¬P (p.1,q.2.1,p.2.2) := (fun s3_4 => erased1 e6 t2 s3_4)
    let hs3_5 : ¬P (p.1,p.2.1,r.2.2) := (fun s3_5 => erased0 e6 t2 s3_5)
    let hs3_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s3_6 => lost e6 t2 s3_6)
    let hs3_7 : P (r.1,q.2.1,q.2.2) := Classical.byContradiction (fun s3_7 => hg.planeY q.2.1 q.1 r.1 q.2.2 r.2.2 e0.1 t2 t0 s3_7)
    let hs3_8 : ¬P (r.1,p.2.1,q.2.2) := (fun s3_8 => erased4 e5 hs3_7 s3_8)
    let hs3_9 : ¬P (p.1,q.2.1,q.2.2) := (fun s3_9 => erased2 e5 hs3_7 s3_9)
    let hs3_10 : ¬P (p.1,p.2.1,q.2.2) := (fun s3_10 => erased0 e5 hs3_7 s3_10)
    let hs3_11 : ¬P (q.1,q.2.1,p.2.2) := (fun s3_11 => hg.planeY q.2.1 q.1 r.1 p.2.2 r.2.2 s3_11 t2 t0 hs3_0)
    let hs3_12 : ¬P (q.1,p.2.1,r.2.2) := (fun s3_12 => hg.planeZ r.2.2 q.1 r.1 p.2.1 r.2.1 s3_12 e1.1 t1 hs3_1)
    Classical.byCases (p := P (q.1,r.2.1,q.2.2)) (fun t3 =>
    let hs4_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s4_1 => erased4 e3 t3 s4_1)
    let hs4_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s4_2 => erased3 e3 t3 s4_2)
    deny e0 hs3_6 hs3_10 hs3_4 hs3_9 hs4_2 hs4_1 hs3_11) (fun t3 =>
    let hs4_0 : ¬P (q.1,r.2.1,p.2.2) := (fun s4_0 => hg.planeX q.1 q.2.1 r.2.1 q.2.2 p.2.2 e0.1 s4_0 hs3_11 t3)
    let hs4_1 : ¬P (p.1,r.2.1,q.2.2) := (fun s4_1 => hg.planeZ q.2.2 p.1 q.1 r.2.1 q.2.1 s4_1 e0.1 hs3_9 t3)
    Classical.byCases (p := P (q.1,p.2.1,q.2.2)) (fun t4 =>
    let hs5_0 : ¬P (r.1,r.2.1,q.2.2) := (fun s5_0 => hg.planeZ q.2.2 q.1 r.1 p.2.1 r.2.1 t4 s5_0 t3 hs3_8)
    let hs5_1 : ¬P (r.1,r.2.1,p.2.2) := (fun s5_1 => hg.planeX r.1 q.2.1 r.2.1 q.2.2 p.2.2 hs3_7 s5_1 hs3_0 hs5_0)
    let hs5_2 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s5_2 => hg.planeY p.2.1 p.1 q.1 p.2.2 q.2.2 hs3_6 t4 hs3_10 s5_2)
    Classical.byCases (p := P (p.1,r.2.1,r.2.2)) (fun t5 =>
    let hs6_0 : ¬P (p.1,r.2.1,p.2.2) := (fun s6_0 => avoid3 hs3_6 hs3_2 hs5_2 hs3_5 hs3_1 hs3_12 hs3_10 hs3_8 t4 s6_0 hs5_1 hs4_0 t5 e1.1 t1 hs4_1 hs5_0 t3 hs3_4 hs3_0 hs3_11 hs3_3 t2 t0 hs3_9 hs3_7 e0.1)
    hg.planeX p.1 p.2.1 r.2.1 p.2.2 r.2.2 hs3_6 t5 hs3_5 hs6_0) (fun t5 =>
    let hs6_0 : P (p.1,r.2.1,p.2.2) := Classical.byContradiction (fun s6_0 => deny e1 hs3_6 hs3_5 s6_0 t5 hs3_2 hs3_1 hs5_1)
    hg.planeY r.2.1 p.1 r.1 p.2.2 r.2.2 hs6_0 e1.1 t5 hs5_1)) (fun t4 =>
    let hs5_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s5_0 => deny e0 hs3_6 hs3_10 hs3_4 hs3_9 s5_0 t4 hs3_11)
    hg.planeX q.1 p.2.1 q.2.1 p.2.2 q.2.2 hs5_0 e0.1 t4 hs3_11))) (fun t2 =>
    Classical.byCases (p := P (r.1,r.2.1,q.2.2)) (fun t3 =>
    let hs4_0 : ¬P (r.1,r.2.1,p.2.2) := (fun s4_0 => erased5 e7 t3 s4_0)
    let hs4_1 : ¬P (r.1,p.2.1,q.2.2) := (fun s4_1 => erased4 e7 t3 s4_1)
    let hs4_2 : ¬P (r.1,p.2.1,p.2.2) := (fun s4_2 => erased3 e7 t3 s4_2)
    let hs4_3 : ¬P (p.1,r.2.1,q.2.2) := (fun s4_3 => erased2 e7 t3 s4_3)
    let hs4_4 : ¬P (p.1,r.2.1,p.2.2) := (fun s4_4 => erased1 e7 t3 s4_4)
    let hs4_5 : ¬P (p.1,p.2.1,q.2.2) := (fun s4_5 => erased0 e7 t3 s4_5)
    let hs4_6 : P (p.1,p.2.1,p.2.2) := Classical.byContradiction (fun s4_6 => lost e7 t3 s4_6)
    let hs4_7 : ¬P (r.1,q.2.1,p.2.2) := (fun s4_7 => hg.planeX r.1 q.2.1 r.2.1 p.2.2 r.2.2 s4_7 e1.1 t2 hs4_0)
    let hs4_8 : ¬P (q.1,r.2.1,p.2.2) := (fun s4_8 => hg.planeY r.2.1 q.1 r.1 p.2.2 r.2.2 s4_8 e1.1 t1 hs4_0)
    Classical.byCases (p := P (r.1,q.2.1,q.2.2)) (fun t4 =>
    let hs5_0 : ¬P (p.1,q.2.1,q.2.2) := (fun s5_0 => erased2 e5 t4 s5_0)
    let hs5_1 : ¬P (p.1,q.2.1,p.2.2) := (fun s5_1 => erased1 e5 t4 s5_1)
    let hs5_2 : ¬P (r.1,p.2.1,r.2.2) := (fun s5_2 => hg.planeX r.1 p.2.1 q.2.1 r.2.2 q.2.2 s5_2 t4 hs4_1 t2)
    let hs5_3 : ¬P (q.1,p.2.1,r.2.2) := (fun s5_3 => hg.planeZ r.2.2 q.1 r.1 p.2.1 r.2.1 s5_3 e1.1 t1 hs5_2)
    let hs5_4 : ¬P (p.1,q.2.1,r.2.2) := (fun s5_4 => hg.planeY q.2.1 p.1 r.1 r.2.2 q.2.2 s5_4 t4 hs5_0 t2)
    Classical.byCases (p := P (p.1,r.2.1,r.2.2)) (fun t5 =>
    let hs6_0 : ¬P (q.1,r.2.1,q.2.2) := (fun s6_0 => hg.planeY r.2.1 p.1 q.1 r.2.2 q.2.2 t5 s6_0 hs4_3 t1)
    let hs6_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s6_1 => hg.planeZ q.2.2 q.1 r.1 p.2.1 r.2.1 s6_1 t3 hs6_0 hs4_1)
    let hs6_2 : P (p.1,p.2.1,r.2.2) := Classical.byContradiction (fun s6_2 => hg.planeX p.1 p.2.1 r.2.1 p.2.2 r.2.2 hs4_6 t5 s6_2 hs4_4)
    Classical.byCases (p := P (q.1,q.2.1,p.2.2)) (fun t6 =>
    let hs7_0 : ¬P (q.1,p.2.1,p.2.2) := (fun s7_0 => avoid0 hs4_6 hs4_5 hs6_2 hs5_1 hs5_0 hs5_4 hs4_4 hs4_3 t5 s7_0 hs6_1 hs5_3 t6 e0.1 t0 hs4_8 hs6_0 t1 hs4_2 hs4_1 hs5_2 hs4_7 t4 t2 hs4_0 t3 e1.1)
    hg.planeZ p.2.2 p.1 q.1 p.2.1 q.2.1 hs4_6 t6 hs5_1 hs7_0) (fun t6 =>
    let hs7_0 : P (q.1,p.2.1,p.2.2) := Classical.byContradiction (fun s7_0 => deny e0 hs4_6 hs4_5 hs5_1 hs5_0 s7_0 hs6_1 t6)
    hg.planeX q.1 p.2.1 q.2.1 p.2.2 q.2.2 hs7_0 e0.1 hs6_1 t6)) (fun t5 =>
    let hs6_0 : P (p.1,p.2.1,r.2.2) := Classical.byContradiction (fun s6_0 => deny e1 hs4_6 s6_0 hs4_4 t5 hs4_2 hs5_2 hs4_0)
    hg.planeZ r.2.2 p.1 r.1 p.2.1 r.2.1 hs6_0 e1.1 t5 hs5_2)) (fun t4 =>
    let hs5_0 : P (q.1,r.2.1,q.2.2) := Classical.byContradiction (fun s5_0 => hg.planeZ q.2.2 q.1 r.1 q.2.1 r.2.1 e0.1 t3 s5_0 t4)
    let hs5_1 : ¬P (q.1,p.2.1,q.2.2) := (fun s5_1 => erased4 e3 hs5_0 s5_1)
    let hs5_2 : ¬P (q.1,p.2.1,p.2.2) := (fun s5_2 => erased3 e3 hs5_0 s5_2)
    let hs5_3 : ¬P (q.1,p.2.1,r.2.2) := (fun s5_3 => hg.planeX q.1 p.2.1 r.2.1 r.2.2 q.2.2 s5_3 hs5_0 hs5_1 t1)
    let hs5_4 : ¬P (p.1,r.2.1,r.2.2) := (fun s5_4 => hg.planeY r.2.1 p.1 q.1 r.2.2 q.2.2 s5_4 hs5_0 hs4_3 t1)
    let hs5_5 : ¬P (p.1,q.2.1,r.2.2) := (fun s5_5 => hg.planeZ r.2.2 p.1 r.1 q.2.1 r.2.1 s5_5 e1.1 hs5_4 t2)
    let hs5_6 : ¬P (p.1,q.2.1,q.2.2) := (fun s5_6 => hg.planeZ q.2.2 p.1 r.1 q.2.1 r.2.1 s5_6 t3 hs4_3 t4)
    Classical.byCases (p := P (q.1,q.2.1,p.2.2)) (fun t5 =>
    let hs6_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s6_0 => hg.planeZ p.2.2 p.1 q.1 p.2.1 q.2.1 hs4_6 t5 s6_0 hs5_2)
    Classical.byCases (p := P (r.1,p.2.1,r.2.2)) (fun t6 =>
    let hs7_0 : ¬P (p.1,p.2.1,r.2.2) := (fun s7_0 => avoid5 hs4_6 hs4_4 hs6_0 hs4_2 hs4_0 hs4_7 hs5_2 hs4_8 t5 s7_0 hs5_4 hs5_5 t6 e1.1 t2 hs5_3 t1 t0 hs4_5 hs4_3 hs5_6 hs4_1 t3 t4 hs5_1 hs5_0 e0.1)
    hg.planeY p.2.1 p.1 r.1 p.2.2 r.2.2 hs4_6 t6 hs7_0 hs4_2) (fun t6 =>
    let hs7_0 : P (p.1,p.2.1,r.2.2) := Classical.byContradiction (fun s7_0 => deny e1 hs4_6 s7_0 hs4_4 hs5_4 hs4_2 t6 hs4_0)
    hg.planeZ r.2.2 p.1 r.1 p.2.1 r.2.1 hs7_0 e1.1 hs5_4 t6)) (fun t5 =>
    let hs6_0 : P (p.1,q.2.1,p.2.2) := Classical.byContradiction (fun s6_0 => deny e0 hs4_6 hs4_5 s6_0 hs5_6 hs5_2 hs5_1 t5)
    hg.planeY q.2.1 p.1 q.1 p.2.2 q.2.2 hs6_0 e0.1 hs5_6 t5))) (fun t3 =>
    let hs4_0 : ¬P (r.1,q.2.1,q.2.2) := (fun s4_0 => hg.planeX r.1 q.2.1 r.2.1 q.2.2 r.2.2 s4_0 e1.1 t2 t3)
    let hs4_1 : P (q.1,r.2.1,q.2.2) := Classical.byContradiction (fun s4_1 => prior t0 s4_1 t1 hs4_0 t2 t3)
    hg.planeY r.2.1 q.1 r.1 q.2.2 r.2.2 hs4_1 e1.1 t1 t3))))

end Ferrers.Stab.Pivot
