import Pivot.Cycle
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot
variable {X Y Z : Type} {P : Arr X Y Z}

/-- Two independent choices of the hidden labels give another valid cycle. -/
theorem switch_nine {p q r : Cell X Y Z} {a : X} {c : Z} (hg : Good P)
    (h : Nine P p (a,q.2) r) (k : Nine P p q (r.1,r.2.1,c)) :
    Nine P p (a,q.2) (r.1,r.2.1,c) := by
  rcases h with ⟨h000,h001,h002,h010,h011,h012,h020,h021,h022,h100,h101,h102,h110,h111,h112,h120,h121,h122,h200,h201,h202,h210,h211,h212,h220,h221,h222⟩
  rcases k with ⟨k000,k001,k002,k010,k011,k012,k020,k021,k022,k100,k101,k102,k110,k111,k112,k120,k121,k122,k200,k201,k202,k210,k211,k212,k220,k221,k222⟩
  have m102 : ¬P (a,p.2.1,c) := fun hh =>
    let hs0_0 : P (a,r.2.1,c) := Classical.byContradiction (fun s0_0 => hg.planeZ c a r.1 p.2.1 r.2.1 hh k222 s0_0 k202)
    let hs0_1 : ¬P (a,q.2.1,c) := (fun s0_1 => hg.dual a r.1 r.2.1 q.2.1 q.2.2 c h121 k212 hs0_0 h111 s0_1 k221 k222 k211)
    hg.planeX a p.2.1 q.2.1 c q.2.2 hh h111 h101 hs0_1
  have m112 : ¬P (a,q.2.1,c) := fun hh =>
    hg.planeZ c p.1 a p.2.1 q.2.1 k002 hh k012 m102
  have m122 : ¬P (a,r.2.1,c) := fun hh =>
    hg.planeX a p.2.1 r.2.1 p.2.2 c h100 hh m102 h120
  exact ⟨k000,k001,k002,k010,k011,k012,k020,k021,k022,h100,h101,m102,h110,h111,m112,h120,h121,m122,k200,k201,k202,k210,k211,k212,k220,k221,k222⟩

end Ferrers.Stab.Pivot
