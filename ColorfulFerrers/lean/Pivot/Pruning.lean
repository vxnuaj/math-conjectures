import Pivot.Base

open Finset Function
open scoped Classical
noncomputable section

namespace Ferrers.Stab.Pivot
open Dist

variable {X Y Z : Type}

/-- A witness of a nonempty section identifies that entire section as
the difference against a single adjacent line. -/
theorem section_eq (S : Arr X Y Z) (h : Good S)
    (u v : X) (b y : Y) (c z : Z) (hop : Opp S (u,b,c) (v,y,z)) :
    (∀ a, Opp S (u,b,c) (a,y,z) ↔ S (a,y,z) ∧ ¬ S (a,b,z)) ∨
    (∀ a, Opp S (u,b,c) (a,y,z) ↔ S (a,y,z) ∧ ¬ S (a,y,c)) := by
  rcases hop with ⟨hp,_,h₁,h₂,h₃,_,_,_⟩
  have fill (a : X) (ha : S (a,y,z)) (hb : ¬ S (a,b,z)) (hc : ¬ S (a,y,c)) :
      Opp S (u,b,c) (a,y,z) :=
    ⟨hp,ha,h₁,h₂,h₃,fun h' => h.planeX a b y c z h' ha hb hc,hb,hc⟩
  by_cases hx : ∀ a, S (a,y,z) → S (a,y,c) → S (a,b,z)
  · left
    intro a
    constructor
    · rintro ⟨_,ha,_,_,_,_,hb,_⟩
      exact ⟨ha,hb⟩
    · rintro ⟨ha,hb⟩
      exact fill a ha hb (fun hc => hb (hx a ha hc))
  push Not at hx
  obtain ⟨a,ha,hac,hab⟩ := hx
  right
  intro d
  constructor
  · rintro ⟨_,hd,_,_,_,_,_,hdc⟩
    exact ⟨hd,hdc⟩
  · rintro ⟨hd,hdc⟩
    apply fill d hd _ hdc
    intro hdb
    have hpa : S (a,b,c) := by
      by_contra no
      exact h.planeZ c u a b y hp hac h₂ no
    have hpd : S (d,b,c) := by
      by_contra no
      exact h.planeY b u d c z hp hdb h₁ no
    exact h.dual a d b y z c hab hdc hpa ha hac hdb hpd hd

theorem spinOpp {S : Arr X Y Z} {p q : Cell X Y Z} (hop : Opp S p q) :
    Opp (turn S) (spin p) (spin q) := by
  rcases hop with ⟨a,b,c,d,e,f,g,h⟩
  exact ⟨a,b,f,c,g,d,h,e⟩

theorem unspinOpp {S : Arr X Y Z} {p q : Cell X Y Z}
    (hop : Opp (turn S) (spin p) (spin q)) : Opp S p q :=
  spinOpp (spinOpp hop)

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem chainMass {I : Type} [Fintype I] (x : Dist X) (D : I → X → Prop)
    (hc : ∀ i j, (∀ a, D i a → D j a) ∨ (∀ a, D j a → D i a))
    (t : ℝ) (ht : 0<t) :
    x.mass (fun a => ∃ i, D i a ∧ x.mass (D i) < t) ≤ t := by
  let s := univ.filter fun i => x.mass (D i) < t
  by_cases hs : s.Nonempty
  · let A (i : I) := univ.filter (D i)
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => (A i).card) hs
    apply le_trans _ (le_of_lt (mem_filter.mp hi).2)
    apply x.mass_mono
    rintro a ⟨j,hj,lt⟩
    rcases hc i j with h|h
    · have sub : A i ⊆ A j := fun b hb =>
        mem_filter.mpr ⟨mem_univ _, h b (mem_filter.mp hb).2⟩
      have eq := eq_of_subset_of_card_le sub (hmax j (mem_filter.mpr ⟨mem_univ _,lt⟩))
      have m : a ∈ A j := mem_filter.mpr ⟨mem_univ _,hj⟩
      rw [← eq] at m
      exact (mem_filter.mp m).2
    exact h a hj
  have no (a : X) : ¬ (∃ i, D i a ∧ x.mass (D i) < t) := by
    rintro ⟨i,_,lt⟩
    exact hs ⟨i,mem_filter.mpr ⟨mem_univ _,lt⟩⟩
  apply x.upper
  intro a
  rw [if_neg (no a)]
  exact ht.le

def thin (x : Dist X) (S B : Arr X Y Z) (t : ℝ) : Arr X Y Z :=
  fun q => ¬ B q ∧ ∃ p, Opp S p q ∧
    x.mass (fun a => ¬ B (a,q.2) ∧ Opp S p (a,q.2)) < t

theorem lineBound (x : Dist X) (S B : Arr X Y Z) (h : Good S)
    (t : ℝ) (ht : 0 < t) (y : Y) (z : Z) :
    x.mass (fun v => thin x S B t (v,y,z)) ≤ 2*t := by
  let D (b : Y) (a : X) := ¬ B (a,y,z) ∧ S (a,y,z) ∧ ¬ S (a,b,z)
  let F (c : Z) (a : X) := ¬ B (a,y,z) ∧ S (a,y,z) ∧ ¬ S (a,y,c)
  have hd : ∀ i j, (∀ a, D i a → D j a) ∨ (∀ a, D j a → D i a) := by
    intro i j
    by_cases hij : ∀ a, S (a,j,z) → S (a,i,z)
    · exact .inl fun a ha => ⟨ha.1,ha.2.1,fun hh => ha.2.2 (hij a hh)⟩
    push Not at hij
    obtain ⟨b,bj,bi⟩ := hij
    exact .inr fun a ha => ⟨ha.1,ha.2.1,fun ai => h.planeZ z a b i j ai bj ha.2.2 bi⟩
  have hf : ∀ i j, (∀ a, F i a → F j a) ∨ (∀ a, F j a → F i a) := by
    intro i j
    by_cases hij : ∀ a, S (a,y,j) → S (a,y,i)
    · exact .inl fun a ha => ⟨ha.1,ha.2.1,fun hh => ha.2.2 (hij a hh)⟩
    push Not at hij
    obtain ⟨b,bj,bi⟩ := hij
    exact .inr fun a ha => ⟨ha.1,ha.2.1,fun ai => h.planeY y a b i j ai bj ha.2.2 bi⟩
  rw [two_mul]
  refine le_trans ?_ (add_le_add (chainMass x D hd t ht) (chainMass x F hf t ht))
  apply x.mass_add
  rintro v ⟨hv,⟨u,b,c⟩,hop,hsmall⟩
  rcases section_eq S h u v b y c z hop with he|he
  · left
    refine ⟨b,⟨hv,(he v).mp hop⟩,lt_of_le_of_lt (x.mass_mono ?_) hsmall⟩
    exact fun a ha => ⟨ha.1,(he a).mpr ha.2⟩
  right
  refine ⟨c,⟨hv,(he v).mp hop⟩,lt_of_le_of_lt (x.mass_mono ?_) hsmall⟩
  exact fun a ha => ⟨ha.1,(he a).mpr ha.2⟩

theorem rotateMass (x : Dist X) (y : Dist Y) (z : Dist Z) (S : Arr X Y Z) :
    (law x y z).mass S = (law y z x).mass (turn S) := by
  rw [law,times_mass,law,times_mass]
  simp only [times_mass]
  unfold Dist.mass
  rw [x.swap y]
  apply y.congr
  intro b
  rw [x.swap z]
  rfl

theorem thinCost (x : Dist X) (y : Dist Y) (z : Dist Z) (S B : Arr X Y Z)
    (h : Good S) (t : ℝ) (ht : 0<t) :
    (law x y z).mass (thin x S B t) ≤ 2*t := by
  rw [rotateMass,law,times_mass]
  apply y.upper
  intro b
  rw [times_mass]
  exact z.upper (lineBound x S B h t ht b)

omit [Fintype Y] [Fintype Z] in
theorem outsideThin (x : Dist X) (S B : Arr X Y Z) (t : ℝ)
    (p q : Cell X Y Z) (hop : Opp S p q)
    (hb : ¬ B q) (hq : ¬ thin x S B t q) :
    t ≤ x.mass (fun a => ¬ B (a,q.2) ∧ Opp S p (a,q.2)) :=
  le_of_not_gt (fun hlt => hq ⟨hb,p,hop,hlt⟩)

theorem avgLower (x : Dist X) (P : X → Prop) (t c : ℝ)
    (hp : t ≤ x.mass P) (hc : 0 ≤ c) (f : X → ℝ)
    (nn : ∀ a, 0 ≤ f a) (hl : ∀ a, P a → c ≤ f a) :
    c*t ≤ x.avg f := by
  refine le_trans (mul_le_mul_of_nonneg_left hp hc) ?_
  rw [← x.scale]
  apply x.mono
  intro a
  split
  · exact hl a ‹_›
  exact nn a

/-- All opponent sets of mass less than t³ lie in a common exceptional set
of mass at most 6t. Each axis contributes two chains of sections per line. -/
theorem prune (x : Dist X) (y : Dist Y) (z : Dist Z) (S : Arr X Y Z) (h : Good S)
    (t : ℝ) (ht : 0<t) :
    ∃ E : Arr X Y Z, (law x y z).mass E ≤ 6*t ∧
      ∀ p q, Opp S p q → ¬ E q → t^3 ≤ (law x y z).mass (Opp S p) := by
  let E₁ := thin x S (fun _ => False) t
  let D₂ := thin y (turn S) (turn E₁) t
  let E₂ : Arr X Y Z := fun q => E₁ q ∨ D₂ (spin q)
  let D₃ := thin z (turn (turn S)) (turn (turn E₂)) t
  let E : Arr X Y Z := fun q => E₂ q ∨ D₃ (spin (spin q))
  have h₁ : (law x y z).mass E₁ ≤ 2*t := thinCost x y z S _ h t ht
  have h₂ : (law x y z).mass E₂ ≤ 2*t+2*t := by
    refine le_trans ((law x y z).mass_add (Q := E₁) (R := fun q => D₂ (spin q))
      (fun _ hq => hq)) (add_le_add h₁ ?_)
    rw [rotateMass]
    exact thinCost y z x (turn S) _ h.turn t ht
  refine ⟨E,?_,?_⟩
  · rw [show 6*t = 2*t+2*t+2*t by ring]
    refine le_trans ((law x y z).mass_add (Q := E₂) (R := fun q => D₃ (spin (spin q)))
      (fun _ hq => hq)) (add_le_add h₂ ?_)
    rw [rotateMass,rotateMass]
    exact thinCost z x y _ _ h.turn.turn t ht
  intro p q hp hq
  have h3 := outsideThin z (turn (turn S)) (turn (turn E₂)) t
    (spin (spin p)) (spin (spin q)) (spinOpp (spinOpp hp))
    (fun hq' => hq (Or.inl hq')) (fun hq' => hq (Or.inr hq'))
  change t ≤ z.mass (fun c => ¬ E₂ (q.1,q.2.1,c) ∧
    Opp (turn (turn S)) (spin (spin p)) (c,q.1,q.2.1)) at h3
  have inner (b : Y) (c : Z) (hbc : ¬ E₁ (q.1,b,c)) (hop : Opp S p (q.1,b,c)) :
      t ≤ x.mass (fun a => Opp S p (a,b,c)) := by
    apply le_trans (outsideThin x S (fun _ => False) t p (q.1,b,c) hop
      (fun h' => h') hbc)
    exact x.mass_mono fun _ ha => ha.2
  have middle (c : Z) (hc : ¬ E₂ (q.1,q.2.1,c))
      (hop : Opp (turn (turn S)) (spin (spin p)) (c,q.1,q.2.1)) :
      t*t ≤ y.avg (fun b => x.mass (fun a => Opp S p (a,b,c))) := by
    have h2 := outsideThin y (turn S) (turn E₁) t (spin p) (q.2.1,c,q.1)
      (spinOpp (spinOpp hop)) (fun h' => hc (Or.inl h')) (fun h' => hc (Or.inr h'))
    refine avgLower y _ t t h2 ht.le _ (fun _ => x.mass_nn _) ?_
    intro b hb
    exact inner b c hb.1 (unspinOpp hb.2)
  rw [rotateMass,law,times_mass]
  simp only [times_mass]
  rw [y.swap z,show t^3 = t*t*t by ring]
  refine avgLower z _ t (t*t) h3 (mul_nonneg ht.le ht.le) _
    (fun _ => y.nonneg fun _ => x.mass_nn _) ?_
  intro c hc
  exact middle c hc.1 hc.2

end Ferrers.Stab.Pivot
