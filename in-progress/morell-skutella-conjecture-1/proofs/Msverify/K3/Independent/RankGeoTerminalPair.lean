/- A common model for the terminal and middle-event geometries. -/
import Msverify.K3.Independent.RankGeoBase

namespace Msverify.K3.LastEvent.Geo
open Finset
variable {D b n : ℕ} {x y z w : Fin n} {L : Finset (Fin n)}

/-- A basis uses a slot of A and a slot outside W. Each of W and Aᶜ
can support a line, and W ∩ Aᶜ is empty or a single point. -/
structure TwoLines (n : ℕ) where
  A : Finset (Fin n)
  W : Finset (Fin n)
  sub : A ⊆ W
  Q : Fin n → Fin n → Prop
  irrefl : ∀ x, ¬ Q x x
  sym : ∀ {x y}, Q x y → Q y x
  sep : ∀ {x y z}, Q x y → Q x z ∨ Q z y
  apartA : ∀ {x y}, x ∈ A → y ∉ A → Q x y
  apartW : ∀ {x y}, x ∈ W → y ∉ W → Q x y
  center : ∀ {x y}, x ∈ W → x ∉ A → y ∈ W → y ∉ A → ¬ Q x y

namespace TwoLines

variable (p : TwoLines n)

def rank : Rank n where
  Q := p.Q
  U x y z := p.Q x y ∧ p.Q x z ∧ p.Q y z ∧
    (x ∈ p.A ∨ y ∈ p.A ∨ z ∈ p.A) ∧ (x ∉ p.W ∨ y ∉ p.W ∨ z ∉ p.W)

structure Bounds (D b : ℕ) : Prop where
  points : ∀ x, (p.rank.pt x).card ≤ D
  first : p.W.card ≤ 2*D
  second : p.Aᶜ.card ≤ D+b
  mixed : ∀ x ∈ p.A, ∀ y ∉ p.W, (p.rank.pt x).card + (p.rank.pt y).card ≤ D+b

theorem eqA (q : ¬ p.Q x y) : x ∈ p.A ↔ y ∈ p.A :=
  ⟨fun h => by_contra fun k => q (p.apartA h k),
   fun h => by_contra fun k => q (p.sym (p.apartA h k))⟩

theorem eqW (q : ¬ p.Q x y) : x ∈ p.W ↔ y ∈ p.W :=
  ⟨fun h => by_contra fun k => q (p.apartW h k),
   fun h => by_contra fun k => q (p.sym (p.apartW h k))⟩

theorem swap (h : p.rank.U x y z) : p.rank.U y x z := by
  obtain ⟨q,s,t,u,v⟩ := h
  exact ⟨p.sym q,t,s,by grind,by grind⟩

theorem flip (h : p.rank.U x y z) : p.rank.U x z y := by
  obtain ⟨q,s,t,u,v⟩ := h
  exact ⟨s,q,p.sym t,by grind,by grind⟩

theorem aug (h : p.rank.U x y z) (q : p.Q x w) :
    p.rank.U x y w ∨ p.rank.U x w z := by
  obtain ⟨a,c,d,e,f⟩ := h
  by_cases s : p.Q y w
  · by_cases t : p.Q w z
    · have key := p.center (x:=x) (y:=w)
      simp only [rank]
      grind
    have hA := p.eqA t
    have hW := p.eqW t
    exact Or.inl ⟨a,q,s,by grind,by grind⟩
  have hA := p.eqA s
  have hW := p.eqW s
  exact Or.inr ⟨q,c,(p.sep d).resolve_left s,by grind,by grind⟩

theorem lineW (q : p.Q x y) (hx : x ∈ p.W) (hy : y ∈ p.W) :
    p.rank.ln x y = p.W := by
  ext z
  rw [Rank.mem_ln]
  constructor
  · intro h
    by_contra hz
    exact h ⟨q,p.apartW hx hz,p.apartW hy hz,
      by have := p.center hx (y:=y); grind,Or.inr (Or.inr hz)⟩
  rintro hz ⟨_,_,_,_,h⟩
  grind

theorem lineAc (q : p.Q x y) (hx : x ∉ p.A) (hy : y ∉ p.A) :
    p.rank.ln x y = p.Aᶜ := by
  ext z
  rw [Rank.mem_ln,mem_compl]
  constructor
  · intro h hz
    exact h ⟨q,p.sym (p.apartA hz hx),p.sym (p.apartA hz hy),Or.inr (Or.inr hz),
      by have := p.center (x:=x) (y:=y); grind⟩
  rintro hz ⟨_,_,_,h,_⟩
  grind

theorem lineMixed (q : p.Q x y) (hx : x ∈ p.A) (hy : y ∉ p.W) :
    p.rank.ln x y ⊆ p.rank.pt x ∪ p.rank.pt y := by
  intro z hz
  rw [Rank.mem_ln] at hz
  rw [mem_union,Rank.mem_pt,Rank.mem_pt]
  by_contra! h
  exact hz ⟨q,h.1,h.2,Or.inl hx,Or.inr (Or.inl hy)⟩

variable {p}

theorem Bounds.lineType (h : p.Bounds D b) (q : p.Q x y) :
    p.rank.ln x y = p.W ∨ (p.rank.ln x y).card ≤ D+b := by
  have mix {i j : Fin n} (q : p.Q i j) (hi : i ∈ p.A) (hj : j ∉ p.W) :
      (p.rank.ln i j).card ≤ D+b :=
    (card_le_card (p.lineMixed q hi hj)).trans
      ((card_union_le _ _).trans (h.mixed _ hi _ hj))
  by_cases wx : x ∈ p.W
  · by_cases wy : y ∈ p.W
    · exact Or.inl (p.lineW q wx wy)
    by_cases ax : x ∈ p.A
    · exact Or.inr (mix q ax wy)
    exact Or.inr (by rw [p.lineAc q ax (mt (@p.sub y) wy)]; exact h.second)
  by_cases ay : y ∈ p.A
  · have e : p.rank.ln x y = p.rank.ln y x := by
      ext z
      simp only [Rank.mem_ln]
      exact ⟨mt p.swap, mt p.swap⟩
    exact Or.inr (e ▸ mix (p.sym q) ay wx)
  exact Or.inr (by rw [p.lineAc q (mt (@p.sub x) wx) ay]; exact h.second)

theorem Bounds.large (h : p.Bounds D b) (hl : p.rank.Line D b L) : L = p.W := by
  obtain ⟨lo,x,y,q,rfl⟩ := hl
  exact (h.lineType q).resolve_right lo.not_ge

theorem Bounds.good (h : p.Bounds D b) (hd : b < D) : p.rank.Good D := by
  refine ⟨p.irrefl,p.sym,p.sep,p.swap,p.flip,fun u => u.1,p.aug,h.points,?_⟩
  intro x y q
  rcases h.lineType q with e|le
  · rw [e]
    exact h.first
  omega

end TwoLines
end Msverify.K3.LastEvent.Geo
