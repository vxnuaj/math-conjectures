/- Pulling the two directed companion positions through events that avoid
a large point. See RankArrows.md for the precise scope. -/
import Msverify.K3.Independent.RankArrowsMiddle

namespace Msverify.K3.RankArrows

open Finset

variable {ι : Type*} [DecidableEq ι] {D b : ℕ} {R R' : ι → ι → Prop}
  {C V W J : Finset ι} {x y : ι}

/-- Each exterior v has a uniform orientation to the entire event C.
Some v is an out-neighbor of all C. -/
theorem start (hb : b ≤ D) (big : D < C.card) (many : b ≤ V.card)
    (dis : Disjoint C V)
    (common : ∃ v ∈ V, ∀ c ∈ C, R c v)
    (orient : ∀ v ∈ V, (∀ c ∈ C, R c v) ∨ (∀ c ∈ C, R v c)) :
    Wins D b (C ∪ V) R := by
  obtain ⟨a,va,ha⟩ := common
  let r (x y : ι) := R x y ∧ (x ∈ C ∧ y ∈ V ∨ x ∈ V ∧ y ∈ C)
  have cv (i j) (ci : i ∈ C) (vj : j ∈ V) : Adj r i j := by
    rcases orient _ vj with o|o
    · exact Or.inl ⟨o _ ci,Or.inl ⟨ci,vj⟩⟩
    exact Or.inr ⟨o _ ci,Or.inr ⟨vj,ci⟩⟩
  have da (i) (ci : i ∈ C) : r i a := ⟨ha i ci,Or.inl ⟨ci,va⟩⟩
  refine ⟨_,Subset.refl _,r,?_,fun _ _ e => e.1⟩
  constructor
  · rintro x y ⟨_,⟨cx,vy⟩|⟨vx,cy⟩⟩
    · exact ⟨mem_union_left _ cx,mem_union_right _ vy,
        fun t => disjoint_left.mp dis (t ▸ cx) vy⟩
    exact ⟨mem_union_right _ vx,mem_union_left _ cy,
        fun t => disjoint_left.mp dis (t.symm ▸ cy) vx⟩
  · rw [card_union_of_disjoint dis]; omega
  · rintro x y z ⟨_,pair⟩ sz
    rcases pair with ⟨cx,vy⟩|⟨vx,cy⟩
    · rcases mem_union.mp sz with cz|vz
      · exact Or.inr (cv _ _ cz vy)
      exact Or.inl (cv _ _ cx vz).symm
    rcases mem_union.mp sz with cz|vz
    · exact Or.inl (cv _ _ cz vx)
    exact Or.inr (cv _ _ cy vz).symm
  · intro x sx
    rcases mem_union.mp sx with cx|vx
    · exact ⟨V,many,fun _ vy => cv _ _ cx vy⟩
    exact ⟨C,by omega,fun _ ci => (cv _ _ ci vx).symm⟩
  · exact ⟨C,big.le,fun _ ci => ⟨a,da _ ci⟩⟩
  intro P Q p q separate x y z px e sz qz
  obtain ⟨i,ci,pi⟩ : ∃ i ∈ C, P i := by
    rcases e.2 with h|h
    · exact ⟨_,h.1,px⟩
    exact ⟨_,h.2,p px e⟩
  have pa := p pi (da _ ci)
  rcases mem_union.mp sz with cz|vz
  · exact separate _ pa (q qz (da _ cz))
  rcases cv _ _ ci vz with h|h
  · exact separate _ (p pi h) qz
  exact separate _ pi (q qz h)

/-- Transfer across J, reading the arrows backwards from W to W ∪ J.
The caller supplies the exchange and weighted-test interpretation. -/
theorem Wins.pullback (h : Wins D b W R) (hb : b ≤ D) (room : (W ∪ J).card < 2 * D)
    (move : ∀ x ∈ W ∪ J, ∀ y ∈ W ∪ J, x ≠ y →
      (D < J.card → x ∈ J ∨ y ∈ J) → (x ∈ J → y ∈ J → b ≤ J.card) →
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → R i j →
        Forward.Exchange J x i → Forward.Exchange J y j → R' x y) :
    Wins D b (W ∪ J) R' := by
  obtain ⟨S,sw,r,g,inc⟩ := h
  have sub := union_subset_union sw (Subset.refl J)
  have lift (x y : ι) (e : Step D b J r x y) : R' x y := by
    obtain ⟨sx,sy,_⟩ := Step.ends g e
    obtain ⟨n,t,u,i,j,a,m,p⟩ := e
    obtain ⟨si,sj,ne⟩ := g.ends a
    exact move _ (sub sx) _ (sub sy) n t u _ (sw si) _ (sw sj) ne (inc a) m p
  by_cases small : J.card ≤ D
  · by_cases hit : ∃ i ∈ J, i ∈ S
    · exact ⟨_,sub,_,g.small small hit,fun _ _ e => lift _ _ e⟩
    refine ⟨S,sw.trans subset_union_left,r,g,fun x y a => lift _ _ ?_⟩
    exact Step.outside_old small g (fun j => hit ⟨x,j,(g.ends a).1⟩) a
  have mid := g.middle hb (lt_of_not_ge small) ((card_le_card sub).trans_lt room)
  refine ⟨_,?_,_,mid,fun _ _ a => lift _ _ a⟩
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact mem_union_right _ h
  exact mem_union_left _ (sw (mem_outer.mp h).1.1)

end Msverify.K3.RankArrows
