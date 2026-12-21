import Pivot.Base

/-! The forbidden squares and the forbidden complementary antipodes
characterize geodesic connectivity of the complement. -/

open scoped Classical
noncomputable section
namespace Ferrers.Stab.Pivot

variable {X Y Z : Type}

def mismatch {A : Type} (a b : A) : ℕ := if a = b then 0 else 1

def hamming (p q : Cell X Y Z) : ℕ :=
  mismatch p.1 q.1 + mismatch p.2.1 q.2.1 + mismatch p.2.2 q.2.2

/-- A walk of exactly n one-coordinate moves, with every vertex in P. -/
inductive GridPath (P : Arr X Y Z) : Cell X Y Z → Cell X Y Z → ℕ → Prop
  | stop {p} (hp : P p) : GridPath P p p 0
  | step {p r q n} (hp : P p) (move : hamming p r = 1) (tail : GridPath P r q n) :
      GridPath P p q (n+1)

/-- Each pair of members admits an internal path of length equal to its Hamming distance. -/
def IsometricSet (P : Arr X Y Z) : Prop :=
  ∀ p q, P p → P q → GridPath P p q (hamming p q)

theorem mismatch_triangle {A : Type} (a b c : A) :
    mismatch a c ≤ mismatch a b + mismatch b c := by
  unfold mismatch
  split_ifs <;> grind

theorem hamming_triangle (p r q : Cell X Y Z) :
    hamming p q ≤ hamming p r + hamming r q := by
  unfold hamming
  have hx := mismatch_triangle p.1 r.1 q.1
  have hy := mismatch_triangle p.2.1 r.2.1 q.2.1
  have hz := mismatch_triangle p.2.2 r.2.2 q.2.2
  omega

theorem GridPath.lower {P : Arr X Y Z} {p q : Cell X Y Z} {n : ℕ}
    (h : GridPath P p q n) : hamming p q ≤ n := by
  induction h with
  | stop => simp [hamming,mismatch]
  | @step p r q n _ move _ ih =>
    exact (hamming_triangle p r q).trans (by omega)

theorem GridPath.start {P : Arr X Y Z} {p q : Cell X Y Z} {n : ℕ}
    (h : GridPath P p q n) : P p := by
  cases h <;> assumption

/-- A move that strictly shortens the remaining distance must replace
one coordinate by the corresponding coordinate of the destination. -/
theorem closer {x a u : X} {y b v : Y} {z c w : Z}
    (move : hamming (x,y,z) (u,v,w) = 1)
    (drop : hamming (u,v,w) (a,b,c) < hamming (x,y,z) (a,b,c)) :
    (x ≠ a ∧ (u,v,w) = (a,y,z)) ∨
    (y ≠ b ∧ (u,v,w) = (x,b,z)) ∨
    (z ≠ c ∧ (u,v,w) = (x,y,c)) := by
  simp only [hamming,mismatch] at move drop
  split_ifs at move <;> first | omega | grind

/-- A local version of isometry, requesting only the first move. -/
def FirstMove (P : Arr X Y Z) : Prop :=
  ∀ (x a : X) (y b : Y) (z c : Z), P (x,y,z) → P (a,b,c) →
    (x,y,z) ≠ (a,b,c) →
    (x ≠ a ∧ P (a,y,z)) ∨ (y ≠ b ∧ P (x,b,z)) ∨ (z ≠ c ∧ P (x,y,c))

theorem isometric_iff_move (P : Arr X Y Z) : IsometricSet P ↔ FirstMove P := by
  constructor
  · intro h x a y b z c hp hq hne
    have path := h (x,y,z) (a,b,c) hp hq
    generalize hd : hamming (x,y,z) (a,b,c) = n at path
    cases path with
    | stop => exact (hne rfl).elim
    | @step _ r _ n _ move tail =>
      obtain ⟨u,v,w⟩ := r
      have drop : hamming (u,v,w) (a,b,c) < hamming (x,y,z) (a,b,c) :=
        tail.lower.trans_lt (by omega)
      rcases closer move drop with ⟨ha,e⟩|⟨hb,e⟩|⟨hc,e⟩
      · exact .inl ⟨ha,e ▸ tail.start⟩
      · exact .inr (.inl ⟨hb,e ▸ tail.start⟩)
      exact .inr (.inr ⟨hc,e ▸ tail.start⟩)
  intro h p q hp hq
  generalize hd : hamming p q = n
  induction n generalizing p with
  | zero =>
    have e : p = q := by
      simp only [hamming,mismatch] at hd
      split_ifs at hd <;> grind
    exact e ▸ GridPath.stop hp
  | succ n ih =>
    obtain ⟨x,y,z⟩ := p
    obtain ⟨a,b,c⟩ := q
    have hne : (x,y,z) ≠ (a,b,c) := by
      intro e
      rw [e] at hd
      simp [hamming,mismatch] at hd
    rcases h x a y b z c hp hq hne with ⟨ha,u⟩|⟨hb,u⟩|⟨hc,u⟩
    · refine .step hp ?_ (ih _ u ?_)
      · simp [hamming,mismatch,ha]
      simp [hamming,mismatch,ha] at hd ⊢
      omega
    · refine .step hp ?_ (ih _ u ?_)
      · simp [hamming,mismatch,hb]
      simp [hamming,mismatch,hb] at hd ⊢
      omega
    refine .step hp ?_ (ih _ u ?_)
    · simp [hamming,mismatch,hc]
    simpa [hamming,mismatch,hc] using hd

theorem Good.first_move {P : Arr X Y Z} (g : Good P) :
    FirstMove (fun p => ¬ P p) := by
  intro x a y b z c hp hq ne
  by_contra! bad
  obtain ⟨hx,hy,hz⟩ := bad
  have hxy (i : x ≠ a) (j : y ≠ b) : P (a,b,z) := by
    by_contra e
    exact g.planeZ z x a b y (hy j) (hx i) hp e
  have hxz (i : x ≠ a) (k : z ≠ c) : P (a,y,c) := by
    by_contra e
    exact g.planeY y x a c z (hz k) (hx i) hp e
  have hyz (j : y ≠ b) (k : z ≠ c) : P (x,b,c) := by
    by_contra e
    exact g.planeX x y b c z (hz k) (hy j) hp e
  by_cases i : x = a
  · subst a
    by_cases j : y = b <;> by_cases k : z = c <;> grind
  by_cases j : y = b
  · subst b
    by_cases k : z = c <;> grind
  by_cases k : z = c
  · subst c
    exact hq (hxy i j)
  exact g.dual x a y b z c hp hq (hz k) (hy j) (hyz j k) (hx i) (hxz i k) (hxy i j)

theorem good_iff_isometric (P : Arr X Y Z) : Good P ↔ IsometricSet (fun p => ¬ P p) := by
  rw [isometric_iff_move]
  refine ⟨Good.first_move, fun h => ?_⟩
  constructor
  · intro x y b z c v w hp hq
    have e := h x x y b c z hp hq
    grind
  · intro y x a z c v w hp hq
    have e := h x a y y c z hp hq
    grind
  · intro z x a y b v w hp hq
    have e := h x a b y z z hp hq
    grind
  · intro x a y b z c hp hq u v _ w _ _
    have e := h x a y b z c hp hq
    grind

end Ferrers.Stab.Pivot
