import Pivot.Base

open Finset Function
open scoped Classical
noncomputable section

namespace Ferrers.Stab.Pivot

/-- Rearrange the three dependent coordinates as a cell. -/
def coords (V : Fin 3 → Type) : Point V ≃ Cell (V 0) (V 1) (V 2) where
  toFun x := (x 0,x 1,x 2)
  invFun p := Fin.cons (α := V) p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 (fun i => Fin.elim0 i)))
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

variable {V : Fin 3 → Type}

def array (P : Rel V) : Arr (V 0) (V 1) (V 2) := fun p => P ((coords V).symm p)

def family (S : Arr (V 0) (V 1) (V 2)) : Rel V := fun p => S (coords V p)

theorem family_array (P : Rel V) : family (array P) = P := by
  funext p
  simp only [family,array,Equiv.symm_apply_apply]

theorem array_family (S : Arr (V 0) (V 1) (V 2)) : array (family (V := V) S) = S := by
  funext p
  simp only [family,array,Equiv.apply_symm_apply]

variable {X Y Z : Type}

def Clean (R : X → Y → Prop) :=
  ∀ x b y c, R x y → R b c → ¬ R x c → ¬ R b y → False

theorem Clean.transpose {R : X → Y → Prop} (h : Clean R) :
    Clean (fun y x => R x y) :=
  fun y c x b p q r s => h x b y c p q s r

theorem Clean.swap {R : X → Y → Prop} (h : Clean R)
    (x b : X) (y c : Y) :
    (R x y ∨ R x c) ∧ (R b y ∨ R b c) →
      R x y ∧ R b y ∨ R x c ∧ R b c := by
  have hf := h x b y c
  have hg := h x b c y
  tauto

theorem noOppTurn (S : Arr X Y Z) (h : ∀ p q, ¬ Opp S p q) :
    ∀ p q, ¬ Opp (turn S) p q := by
  rintro p q ⟨a,b,c,d,e,f,g,k⟩
  exact h (spin (spin p)) (spin (spin q)) ⟨a,b,d,f,k,c,e,g⟩

def pair (q : Bool) (A B : Prop) := if q then A ∧ B else A ∨ B

/-- A checkerboard in a projection witnesses an antipodal obstruction
unless it is already visible in one of the component planes. -/
theorem cleanMerge (S : Arr X Y Z) (h : Good S)
    (hn : ∀ p q, ¬Opp S p q) (q : Bool) (x a : X) :
    Clean (fun y z => pair q (S (x,y,z)) (S (a,y,z))) := by
  intro y b z c
  cases q
  · simp only [pair,Bool.false_eq_true,↓reduceIte,not_or]
    rintro (px|pa) (qx|qa) ⟨xc,ac⟩ ⟨xz,az⟩
    · exact h.planeX x y b z c px qx xc xz
    · exact hn (x,y,z) (a,b,c)
        ⟨px,qa,xc,xz,fun qx => h.planeX x y b z c px qx xc xz,
          fun pa => h.planeX a y b z c pa qa ac az,ac,az⟩
    · exact hn (a,y,z) (x,b,c)
        ⟨pa,qx,ac,az,fun qa => h.planeX a y b z c pa qa ac az,
          fun px => h.planeX x y b z c px qx xc xz,xc,xz⟩
    exact h.planeX a y b z c pa qa ac az
  simp only [pair,↓reduceIte]
  rintro ⟨px,pa⟩ ⟨qx,qa⟩ nc nz
  by_cases xc : S (x,y,c)
  · have ac := fun ac => nc ⟨xc,ac⟩
    have az := Classical.byContradiction (h.planeX a y b z c pa qa ac)
    have xz := fun xz => nz ⟨xz,az⟩
    exact h.dual x a b y z c xz ac qx px xc az qa pa
  have xz := Classical.byContradiction (h.planeX x y b z c px qx xc)
  have az := fun az => nz ⟨xz,az⟩
  have ac : S (a,y,c) := Classical.byContradiction fun ac => h.planeX a y b z c pa qa ac az
  exact h.dual x a y b c z xc az px qx xz ac pa qa

theorem planeSquares (S : Arr (V 0) (V 1) (V 2)) (h : Good S) :
    Squares univ (family (V := V) S) := by
  intro i j _ _ ne a b c d p
  have hx : Clean (fun y z => S (p 0,y,z)) := h.planeX (p 0)
  have hy : Clean (fun x z => S (x,p 1,z)) := h.planeY (p 1)
  have hz : Clean (fun x y => S (x,y,p 2)) := h.planeZ (p 2)
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  · intro m; exact hz.swap a b c d m
  · intro m; exact hy.swap a b c d m
  · intro m; exact hz.transpose.swap a b c d m
  · intro m; exact hx.swap a b c d m
  · intro m; exact hy.transpose.swap a b c d m
  intro m; exact hx.transpose.swap a b c d m

theorem reducedSquares (S : Arr (V 0) (V 1) (V 2)) (h : Good S)
    (hn : ∀ p q, ¬ Opp S p q) (q : Bool) (i : Fin 3) (x u : V i) :
    Squares (univ.erase i) (step q i x u (family (V := V) S)) := by
  have hx := cleanMerge S h hn q
  have hy := cleanMerge (turn S) h.turn (noOppTurn S hn) q
  have hz := cleanMerge (turn (turn S)) h.turn.turn
    (noOppTurn _ (noOppTurn S hn)) q
  intro j k hj hk ne a b c d p
  have ji := (mem_erase.mp hj).1
  have ki := (mem_erase.mp hk).1
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact (ne rfl).elim | exact (ji rfl).elim | exact (ki rfl).elim | skip
  · intro m; exact (hx x u).swap a b c d m
  · intro m; exact (hx x u).transpose.swap a b c d m
  · intro m; exact (hy x u).transpose.swap a b c d m
  · intro m; exact (hy x u).swap a b c d m
  · intro m; exact (hz x u).swap a b c d m
  intro m; exact (hz x u).transpose.swap a b c d m

theorem tiny {s : Finset (Fin 3)} (hs : s.card ≤ 1) (P : Rel V) :
    Ample s P := by
  intro t u A B ha hb ht hu dis
  cases ha with
  | nil => exact le_rfl
  | snoc ha j a b hj =>
    cases hb with
    | nil => exact le_rfl
    | snoc hb k c d hk =>
      have e : j = k := card_le_one.mp hs _ (ht (mem_insert_self ..)) _ (hu (mem_insert_self ..))
      subst k
      exact (disjoint_left.mp dis (mem_insert_self ..) (mem_insert_self ..)).elim

theorem ample_family (S : Arr (V 0) (V 1) (V 2)) (h : Good S)
    (hn : ∀ p q, ¬ Opp S p q) : Ample univ (family (V := V) S) := by
  refine ample_iff.mpr ⟨planeSquares S h, ?_⟩
  intro q i x a hi
  refine ample_iff.mpr ⟨reducedSquares S h hn q i x a, ?_⟩
  intro r j y b hj
  apply tiny
  rw [card_erase_of_mem hj,card_erase_of_mem hi]
  simp

theorem ample_array (P : Rel V) (h : Good (array P))
    (hn : ∀ p q, ¬Opp (array P) p q) : Ample univ P :=
  family_array P ▸ ample_family (V := V) (array P) h hn

theorem opp_failed (S : Arr (V 0) (V 1) (V 2)) (p q : Point V)
    (hop : Opp S (coords V p) (coords V q)) :
    failed univ (family (V := V) S) p q := by
  intro ha
  have sq := (ha.reduce false 0 false true (mem_univ _)).squares
    1 2 (by decide) (by decide) (by decide) false true false true (origin (Fin 3))
  rcases hop with ⟨a,b,c,d,e,f,g,k⟩
  have m := sq ⟨Or.inl (Or.inl a), Or.inr (Or.inr b)⟩
  rcases m with ⟨_,(h|h)⟩ | ⟨(h|h),_⟩
  · exact d h
  · exact k h
  · exact c h
  exact g h

section Complement
variable {I : Type} [DecidableEq I] {W : I → Type} {s : Finset I}

theorem dualBlock {q : Bool} {A : Op W} (ha : Block W q s A) :
    ∃ A' : Op W, Block W (!q) s A' ∧
      ∀ P : Rel W, A (fun x => ¬ P x) = fun x => ¬ A' P x := by
  induction ha with
  | nil => exact ⟨id,.nil,fun _ => rfl⟩
  | snoc _ i a b hi ih =>
    obtain ⟨A',ha',e⟩ := ih
    refine ⟨_,ha'.snoc i a b hi,?_⟩
    intro P
    have eq : step q i a b (fun x => ¬P x) = fun x => ¬step (!q) i a b P x := by
      funext x
      cases q <;> simp only [step,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      all_goals apply propext; tauto
    dsimp only
    rw [eq,e]

theorem ample_not {P : Rel W} (ha : Ample s P) :
    Ample s (fun x => ¬P x) := by
  intro t u A B a b ht hu d x
  obtain ⟨A',a',ea⟩ := dualBlock a
  obtain ⟨B',b',eb⟩ := dualBlock b
  have h := ha (A := B') (B := A') b' a' hu ht d.symm x
  rw [eb,ea,ea,eb]
  exact fun ng g => ng (h g)

theorem failed_not_iff {P : Rel W} (x y : Point W) :
    failed s (fun z => ¬ P z) x y ↔ failed s P x y := by
  constructor
  · exact fun nf h => nf (ample_not h)
  intro nf h
  apply nf
  simpa only [not_not] using ample_not h

end Complement

end Ferrers.Stab.Pivot
