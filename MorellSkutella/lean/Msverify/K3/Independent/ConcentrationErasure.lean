/- Binary reverse moves on five slots. A mass of zero denotes a vacant slot.
   The two heavy tokens are distinguished, and the light token is first. -/
import Mathlib

namespace Msverify.K3.Independent.Concentration.Erasure

abbrev Slot := Fin 5
abbrev Place := Slot × Slot × Slot

def y (p : Place) (i : Slot) : ℕ :=
  (if p.1 = i then 8 else 0) + (if p.2.1 = i then 11 else 0) +
    (if p.2.2 = i then 11 else 0)

def put {α : Type} (x : Slot → α) (i j : Slot) (u v : α) (k : Slot) :=
  if k = i then u else if k = j then v else x k

def child (i j old new : Slot) : Prop :=
  if old = i then new = i ∨ new = j else new = old

def divide (i j : Slot) (p q : Place) : Prop :=
  child i j p.1 q.1 ∧ child i j p.2.1 q.2.1 ∧ child i j p.2.2 q.2.2

def pool (i j : Slot) (p : Place) : Place :=
  let move := fun k => if k = j then i else k
  (move p.1, move p.2.1, move p.2.2)

def fits (p : Place) (i : Slot) (u : ℝ) : Prop := |(y p i : ℝ) - u| ≤ 11

/-- Exact reachable relations for b = 8 and d = 11, allowing arbitrary real splits.
Each transition keeps every placement admitted by the new piles. -/
inductive Reach : (Slot → ℝ) → (Slot → Bool) → (Place → Prop) → Prop where
  | start : Reach ![8,11,11,0,0] ![true,false,false,false,false] (fun p => p = (0,1,2))
  | split {x m R} (h : Reach x m R) (i j : Slot) (u v : ℝ)
      (ne : i ≠ j) (empty : x j = 0) (hu : 0 < u) (hv : 0 < v) (total : x i = u + v) :
      Reach (put x i j u v) (put m i j (m i) (m i))
        (fun q => (∃ p, R p ∧ divide i j p q) ∧ fits q i u ∧ fits q j v)
  | merge {x m R} (h : Reach x m R) (i j : Slot)
      (ne : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
      Reach (put x i j (x i + x j) 0) (put m i j (m i || m j) false)
        (fun q => (∃ p, R p ∧ pool i j p = q) ∧ fits q i (x i + x j))

def Legal (x : Slot → ℝ) (m : Slot → Bool) (r : Slot → ℝ) : Prop :=
  (∀ i, 0 ≤ r i ∧ r i ≤ x i) ∧ (∑ i, r i) < 11 ∧ ∃ i, m i = true ∧ r i < x i

def Accepts (x r : Slot → ℝ) (p : Place) : Prop :=
  ∀ i, (y p i : ℝ) ≤ x i - r i + 11 ∧ (r i = x i → y p i = 0)

def Invariant : Prop :=
  ∀ x m R, Reach x m R → ∀ r, Legal x m r → ∃ p, R p ∧ Accepts x r p

/- Natural number tables compute the exact relation for the particular run. -/
structure Table where
  mass : Slot → ℕ
  mark : Slot → Bool
  rows : List Place

def Table.correct (s : Table) : Prop :=
  Reach (fun i => (s.mass i : ℝ)) s.mark (fun p => p ∈ s.rows)

def Table.start : Table :=
  ⟨![8,11,11,0,0], ![true,false,false,false,false], [(0,1,2)]⟩

theorem start_correct : Table.start.correct := by
  have hm : (fun i => (Table.start.mass i : ℝ)) = ![8,11,11,0,0] := by
    funext i
    fin_cases i <;> norm_num [Table.start, Matrix.cons_val]
  unfold Table.correct
  rw [hm]
  simpa [Table.start] using Reach.start

def check (p : Place) (i : Slot) (u : ℕ) : Bool :=
  decide (u ≤ y p i + 11 ∧ y p i ≤ u + 11)

theorem check_iff (p : Place) (i : Slot) (u : ℕ) : check p i u = true ↔ fits p i u := by
  rw [check, decide_eq_true_eq, fits, abs_le]
  have hv : (u ≤ y p i + 11 ∧ y p i ≤ u + 11) ↔
      ((u : ℝ) ≤ (y p i : ℝ) + 11 ∧ (y p i : ℝ) ≤ u + 11) := by norm_cast
  rw [hv]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

def choices (i j k : Slot) := if k = i then [i,j] else [k]

def children (i j : Slot) (p : Place) : List Place :=
  (choices i j p.1).flatMap fun a =>
    (choices i j p.2.1).flatMap fun b =>
      (choices i j p.2.2).map fun c => (a,b,c)

theorem choices_iff (i j k l : Slot) : l ∈ choices i j k ↔ child i j k l := by
  unfold choices child
  split <;> simp

theorem children_iff (i j : Slot) (p q : Place) :
    q ∈ children i j p ↔ divide i j p q := by
  rcases q with ⟨a,b,c⟩
  simp [children, choices_iff, divide]

def Table.split (s : Table) (i j : Slot) (u v : ℕ) : Table :=
  ⟨put s.mass i j u v, put s.mark i j (s.mark i) (s.mark i),
    (s.rows.flatMap (children i j)).filter fun q => check q i u && check q j v⟩

def Table.merge (s : Table) (i j : Slot) : Table :=
  ⟨put s.mass i j (s.mass i + s.mass j) 0, put s.mark i j (s.mark i || s.mark j) false,
    (s.rows.map (pool i j)).filter fun q => check q i (s.mass i + s.mass j)⟩

theorem cast_put (x : Slot → ℕ) (i j : Slot) (u v : ℕ) :
    (fun k => (↑(put x i j u v k) : ℝ)) = put (fun k => (x k : ℝ)) i j (u : ℝ) (v : ℝ) := by
  funext k
  simp [put]

theorem split_correct {s : Table} {i j : Slot} {u v : ℕ} (h : s.correct)
    (ne : i ≠ j) (empty : s.mass j = 0) (hu : 0 < u) (hv : 0 < v) (total : s.mass i = u + v) :
    (s.split i j u v).correct := by
  simp only [Table.correct, Table.split, cast_put, List.mem_filter, List.mem_flatMap,
    children_iff, Bool.and_eq_true, check_iff]
  exact Reach.split h i j u v ne (by exact_mod_cast empty) (by exact_mod_cast hu)
    (by exact_mod_cast hv) (by exact_mod_cast total)

theorem merge_correct {s : Table} {i j : Slot} (h : s.correct)
    (ne : i ≠ j) (hi : 0 < s.mass i) (hj : 0 < s.mass j) :
    (s.merge i j).correct := by
  simp only [Table.correct, Table.merge, cast_put, List.mem_filter, List.mem_map,
    check_iff, Nat.cast_add, Nat.cast_zero]
  exact Reach.merge h i j ne (by exact_mod_cast hi) (by exact_mod_cast hj)

def before : Table :=
  Table.start |>.split 0 3 4 4 |>.split 1 4 8 3 |>.merge 1 0
    |>.split 2 0 8 3 |>.merge 2 3 |>.split 1 3 7 5 |>.merge 1 0
    |>.split 2 0 7 5

def after : Table := before.merge 2 4
def last : Table := after.merge 1 2

theorem before_correct : before.correct := by
  unfold before
  repeat' first | apply split_correct | apply merge_correct | exact start_correct | decide +kernel

theorem after_correct : after.correct :=
  merge_correct before_correct (by decide) (by decide +kernel) (by decide +kernel)

theorem last_correct : last.correct :=
  merge_correct after_correct (by decide) (by decide +kernel) (by decide +kernel)

noncomputable def x : Slot → ℝ := ![5,20,0,5,0]
def marked : Slot → Bool := ![true,true,false,true,false]
def rows : List Place := [(1,3,1), (3,1,1), (3,1,0), (1,1,0), (0,1,1), (0,3,1)]
noncomputable def r : Slot → ℝ := ![5,0,0,5,0]

theorem reachable : Reach x marked (fun p => p ∈ rows) := by
  have hx : ∀ i, last.mass i = (![5,20,0,5,0] : Slot → ℕ) i := by decide +kernel
  have hx' : (fun i => (last.mass i : ℝ)) = x := by
    funext i
    rw [hx]
    fin_cases i <;> norm_num [x, Matrix.cons_val]
  have hm : ∀ i, last.mark i = marked i := by decide +kernel
  have hr : last.rows = [(1,3,1), (3,1,1), (3,1,0), (1,1,0), (3,1,0),
      (1,1,0), (0,1,1), (0,3,1), (1,3,1), (0,3,1)] := by decide +kernel
  have ha := last_correct
  unfold Table.correct at ha
  rw [hx', funext hm, hr] at ha
  convert ha using 1
  funext p
  simp [rows]
  tauto

theorem legal : Legal x marked r := by
  refine ⟨?_, ?_, 1, rfl, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x, r, Matrix.cons_val]
  · norm_num [r, Fin.sum_univ_succ, Matrix.cons_val]
  · norm_num [x, r]

/-- At this stage failure requires fully erasing both piles of mass five. -/
theorem accepted_iff {z : Slot → ℝ} (hz : Legal x marked z) :
    (∃ p, p ∈ rows ∧ Accepts x z p) ↔ z 0 < 5 ∨ z 3 < 5 := by
  obtain ⟨box, total, _⟩ := hz
  have h₀ : 0 ≤ z 0 ∧ z 0 ≤ 5 := box 0
  have h₁ : 0 ≤ z 1 := (box 1).1
  have h₂ : 0 ≤ z 2 ∧ z 2 ≤ 0 := box 2
  have h₃ : 0 ≤ z 3 ∧ z 3 ≤ 5 := box 3
  have h₄ : 0 ≤ z 4 ∧ z 4 ≤ 0 := box 4
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at total
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) < 11 at total
  constructor
  · rintro ⟨p,hp,h⟩
    have used : ∀ q ∈ rows, y q 0 ≠ 0 ∨ y q 3 ≠ 0 := by decide +kernel
    rcases used p hp with ha | hb
    · exact Or.inl (lt_of_le_of_ne h₀.2 (fun e => ha ((h 0).2 e)))
    · exact Or.inr (lt_of_le_of_ne h₃.2 (fun e => hb ((h 3).2 e)))
  · intro keep
    by_cases left : z 0 < 5
    · by_cases right : z 3 < 5
      · refine ⟨(3,1,0), by decide, ?_⟩
        intro i
        fin_cases i <;> constructor <;> simp +decide [x, y, Matrix.cons_val] <;> linarith
      · refine ⟨(0,1,1), by decide, ?_⟩
        intro i
        fin_cases i <;> constructor <;> simp +decide [x, y, Matrix.cons_val] <;> linarith
    · have right := keep.resolve_left left
      refine ⟨(3,1,1), by decide, ?_⟩
      intro i
      fin_cases i <;> constructor <;> simp +decide [x, y, Matrix.cons_val] <;> linarith

theorem none_accepted : ¬ ∃ p, p ∈ rows ∧ Accepts x r p := by
  rw [accepted_iff legal]
  change ¬ ((5 : ℝ) < 5 ∨ (5 : ℝ) < 5)
  norm_num

theorem fails : ¬ Invariant :=
  fun h => none_accepted (h x marked _ reachable r legal)

/- The ninth move alone destroys the proposed property. -/
noncomputable def Table.real (s : Table) (i : Slot) : ℝ := s.mass i

def Protected (s : Table) : Prop :=
  ∀ z, Legal s.real s.mark z → ∃ p ∈ s.rows, Accepts s.real z p

theorem singleton_loads {a z : Slot → ℝ} {p : Place}
    (box : ∀ i, 0 ≤ z i ∧ z i ≤ a i) (single : ∀ i, y p i ≤ 11)
    (survive : z p.1 < a p.1 ∧ z p.2.1 < a p.2.1 ∧ z p.2.2 < a p.2.2) :
    Accepts a z p := by
  intro i
  constructor
  · have h : (y p i : ℝ) ≤ 11 := by exact_mod_cast single i
    linarith [(box i).2]
  · intro he
    have ne (k : Slot) (h : z k < a k) : k ≠ i := by
      intro e
      subst k
      exact (ne_of_lt h) he
    simp [y, ne _ survive.1, ne _ survive.2.1, ne _ survive.2.2]

theorem before_protected : Protected before := by
  intro z hz
  obtain ⟨box, total, _⟩ := hz
  have hm : before.real = ![5,10,7,5,3] := by
    have hx : ∀ i, before.mass i = (![5,10,7,5,3] : Slot → ℕ) i := by decide +kernel
    funext i
    rw [Table.real, hx]
    fin_cases i <;> norm_num [Matrix.cons_val]
  have nonneg (i) := (box i).1
  have z₀ := nonneg 0
  have z₁ := nonneg 1
  have z₂ := nonneg 2
  have z₃ := nonneg 3
  have z₄ := nonneg 4
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at total
  change z 0 + (z 1 + (z 2 + (z 3 + z 4))) < 11 at total
  by_cases v : z 1 < 10
  · by_cases u : z 2 < 7
    · by_cases a : z 0 < 5
      · refine ⟨(0,1,2), by decide +kernel, singleton_loads box (by decide) ?_⟩
        rw [hm]
        exact ⟨a,v,u⟩
      · by_cases b : z 3 < 5
        · refine ⟨(1,3,2), by decide +kernel, singleton_loads box (by decide) ?_⟩
          rw [hm]
          exact ⟨v,b,u⟩
        · refine ⟨(1,4,2), by decide +kernel, singleton_loads box (by decide) ?_⟩
          rw [hm]
          exact ⟨v, show z 4 < 3 by linarith, u⟩
    · refine ⟨(1,3,0), by decide +kernel, singleton_loads box (by decide) ?_⟩
      rw [hm]
      change z 1 < 10 ∧ z 3 < 5 ∧ z 0 < 5
      exact ⟨v, by linarith, by linarith⟩
  · refine ⟨(3,4,2), by decide +kernel, singleton_loads box (by decide) ?_⟩
    rw [hm]
    change z 3 < 5 ∧ z 4 < 3 ∧ z 2 < 7
    exact ⟨by linarith, by linarith, by linarith⟩

theorem after_legal : Legal after.real after.mark r := by
  have h : after.real = ![5,10,10,5,0] := by
    have hx : ∀ i, after.mass i = (![5,10,10,5,0] : Slot → ℕ) i := by decide +kernel
    funext i
    rw [Table.real, hx]
    fin_cases i <;> norm_num [Matrix.cons_val]
  rw [h]
  refine ⟨?_, legal.2.1, 1, by decide +kernel, ?_⟩
  · intro i
    fin_cases i <;> norm_num [r, Matrix.cons_val]
  · change (0 : ℝ) < 10
    norm_num

theorem after_unprotected : ¬ Protected after := by
  intro test
  obtain ⟨p, hp, h⟩ := test r after_legal
  have used : ∀ q ∈ after.rows, y q 0 ≠ 0 ∨ y q 3 ≠ 0 := by decide +kernel
  rcases used p hp with ha | hb
  · exact ha ((h 0).2 (by change (5 : ℝ) = ↑(5 : ℕ); norm_num))
  · exact hb ((h 3).2 (by change (5 : ℝ) = ↑(5 : ℕ); norm_num))

theorem merge_failure :
    before.correct ∧ Protected before ∧ before.mass 2 = 7 ∧ before.mass 4 = 3 ∧
    (before.merge 2 4).correct ∧ ¬ Protected (before.merge 2 4) :=
  ⟨before_correct, before_protected, by decide +kernel, by decide +kernel,
    after_correct, after_unprotected⟩

end Msverify.K3.Independent.Concentration.Erasure
