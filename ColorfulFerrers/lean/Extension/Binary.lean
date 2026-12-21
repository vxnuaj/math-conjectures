import Ferrers
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

abbrev Bits (I : Type) := fun _ : I => Bool
variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {i : I}
def coins (I : Type) : Law (Bits I) where
  p _ _ := 1/4
  pos := by intros; norm_num
  total := by intros; norm_num [Bits,Fintype.sum_bool]

def origin (I : Type) : Point (Bits I) := fun _ => false

theorem positive (t : Finset I) (P : Rel (Bits I)) :
    0 < Hbox (coins I) (origin I) t P := by
  refine prod_pos fun j _ => prod_pos fun x _ => sub_pos.mpr ?_
  apply lt_of_le_of_lt (b := ∑ b, (coins I).p j b)
  · exact sum_le_sum fun a _ => by split <;> [exact le_rfl; exact ((coins I).pos _ _).le]
  norm_num [coins,Bits,Fintype.sum_bool]

theorem binary_eq {P : Rel (Bits I)} (h : Supported s P) :
    Ample s P ↔ minor (coins I) (origin I) s P = Hbox (coins I) (origin I) s P := by
  obtain ⟨g,hg⟩ := rates_exist (coins I)
  have r := from_slices _ _ _ (all_slices (coins I) (origin I) g hg)
    (fun j => (hg j).1) _ _ h (positive s P)
  rcases r with ⟨a,e⟩|⟨a,e⟩
  · exact iff_of_true a e
  exact iff_of_false a ((div_lt_one (positive s P)).mp (e.trans_lt
    (sub_lt_self _ (prod_pos fun j _ => (hg j).1)))).ne

theorem one_split {P : Rel (Bits I)} (h : Supported s P) (hi : i ∈ s)
    (r : ∀ q (a b : Bool), Ample (s.erase i) (step q i a b P))
    (m : ∀ (a b : Bool) j, j ∈ s.erase i → ∀ x, ¬Mixed (atLabel i a P) (atLabel i b P) j x) :
    Ample s P := by
  apply (binary_eq h).mpr
  have e (q : Bool) (a b : Bool) := (binary_eq (h.reduce q i a b)).mp (r q a b)
  apply (assembly _ _ hi (positive s P)).2
  · intro a
    simpa only [repeat_step] using e true a a
  intro a b
  rw [e false a b,e true a b]
  simp only [Hbox,← prod_mul_distrib]
  exact prod_congr rfl fun j hj => prod_congr rfl fun x _ => line_same _ _ _ j x (m a b j hj x)

variable {V : I → Type} {P : Rel V}

def pick (x y : Point V) (z : Point (Bits I)) : Point V :=
  fun i => if z i then y i else x i
def failed (s : Finset I) (P : Rel V) (x y : Point V) :=
  ¬Ample s (fun z : Point (Bits I) => P (pick x y z))

def exclusive (A B : Rel V) (j : I) (u : Point V) (a b : V j) :=
    A (update u j a) ∧ ¬ B (update u j a) ∧ B (update u j b) ∧ ¬ A (update u j b)

def clash [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o : Point V) (s : Finset I) (A B : Rel V) (x y : Point V) :=
  ∃ j ∈ s, ∃ u ∈ grid o (s.erase j),
    exclusive A B j u (x j) (y j) ∨ exclusive B A j u (x j) (y j)

omit [Fintype I] in
theorem pick_update (j : I) (x y : Point V) (z : Point (Bits I)) (a : Bool) :
    pick x y (update z j a) = update (pick x y z) j (if a then y j else x j) := by
  ext l
  by_cases e : l = j
  · subst l; simp [pick]
  simp [pick,e]

theorem mixed_selected [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o x y : Point V) {A B : Rel V}
    (ha : Supported s A) (hb : Supported s B) (j : I) (hj : j ∈ s)
    (z : Point (Bits I)) (mix : Mixed (fun v => A (pick x y v)) (fun v => B (pick x y v)) j z) :
    clash o s A B x y := by
  let u := fun k => if k ∈ s.erase j then pick x y z k else o k
  have hu : u ∈ grid o (s.erase j) := (on_grid _ _ _).mpr fun k hk => if_neg hk
  refine ⟨j,hj,u,hu,?_⟩
  have e (Q : Rel V) (hs : Supported s Q) (b : Bool) :
      Q (pick x y (update z j b)) ↔ Q (update u j (if b then y j else x j)) := by
    rw [pick_update]
    apply hs
    intro l hl
    by_cases ne : l = j
    · subst l; simp
    simp [ne,u,hl]
  obtain ⟨c,d,a,b,f,g⟩ := mix
  change Bool at c d
  simp only [e A ha] at a g
  simp only [e B hb] at b f
  cases c <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, exclusive] at * <;> tauto


omit [Fintype I] in
theorem sup_at (h : Supported s P) (i : I) (a : V i) :
    Supported (s.erase i) (atLabel i a P) := by
  simpa only [repeat_step] using h.reduce true i a a

omit [Fintype I] in
theorem flip_mixed {A B : Rel V} (i : I) (x : Point V) (m : Mixed B A i x) : Mixed A B i x := by
  obtain ⟨a,b,r,t,u,v⟩ := m
  exact ⟨b,a,u,v,r,t⟩

theorem split_fail [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o : Point V) (h : Supported s P) (hi : i ∈ s)
    (a b : V i) (x y : Point V)
    (bad : failed s P (update x i a) (update y i b)) :
    let t := s.erase i
    let A := atLabel i a P
    let B := atLabel i b P
    (failed t A x y ∨ failed t B x y) ∨
    ((failed t (step false i a b P) x y ∨ failed t (step true i a b P) x y) ∨
      clash o t A B x y) := by
  intro t A B
  by_contra! good
  simp only [failed,not_not] at good
  obtain ⟨⟨ca,cb⟩,⟨cu,ci⟩,cm⟩ := good
  let Q : Rel (Bits I) := fun z => P (pick (update x i a) (update y i b) z)
  have hs : Supported s Q := fun u v e => h _ _ fun k hk => by simp only [pick,e k hk]
  have e (z : Point (Bits I)) (r : Bool) :
      Q (update z i r) = P (update (pick x y z) i (if r then b else a)) := by
    unfold Q
    congr 1
    ext j
    by_cases ne : j = i
    · subst j;simp [pick]
    simp [pick,ne]
  apply bad
  apply one_split hs hi
  · have u : step false i false true Q = fun z => step false i a b P (pick x y z) := by
      funext z; simp [step,e]
    have l : step true i false true Q = fun z => step true i a b P (pick x y z) := by
      funext z; simp [step,e]
    have swap (q : Bool) : step q i true false Q = step q i false true Q := by
      funext z; cases q <;> simp [step,and_comm,or_comm]
    have f : atLabel i (V := Bits I) false Q = fun z => A (pick x y z) := by
      funext z; simp [atLabel,A,e]
    have g : atLabel i (V := Bits I) true Q = fun z => B (pick x y z) := by
      funext z; simp [atLabel,B,e]
    intro q c d
    cases c <;> cases d
    · rw [repeat_step,f]; exact ca
    · cases q
      · rw [u]; exact cu
      rw [l]; exact ci
    · rw [swap]
      cases q
      · rw [u];exact cu
      rw [l];exact ci
    rw [repeat_step,g]; exact cb
  intro c d j hj z m
  apply cm
  apply mixed_selected o x y (sup_at h i a) (sup_at h i b) j hj z
  unfold Mixed at m ⊢
  simp only [atLabel,e] at m ⊢
  cases c <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at m
  · obtain ⟨_,_,l,r,_⟩ := m;exact (r l).elim
  · exact m
  · obtain ⟨p,q,r,u,v,l⟩ := m;exact ⟨q,p,v,l,r,u⟩
  obtain ⟨_,_,l,r,_⟩ := m;exact (r l).elim


omit [Fintype I] in
theorem trivial_test (h : s.card ≤ 1) (P : Rel V) (x y : Point V) :
    ¬ failed s P x y := by
  apply not_not.mpr
  intro t u A B ha hb ht hu dis
  cases ha with
  | nil => exact le_rfl
  | snoc ha j a b hj =>
    cases hb with
    | nil => exact le_rfl
    | snoc hb k c d hk =>
      have e : j = k := card_le_one.mp h _ (ht (mem_insert_self ..)) _ (hu (mem_insert_self ..))
      subst k
      exact (disjoint_left.mp dis (mem_insert_self ..) (mem_insert_self ..)).elim

theorem repeat_fail [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (h : Supported s P) (hi : i ∈ s) (a : V i) (x y : Point V)
    (bad : failed s P (update x i a) (update y i a)) :
    failed (s.erase i) (atLabel i a P) x y := by
  rcases split_fail x h hi a a x y bad with (h|h)|((h|h)|h)
  · exact h
  · exact h
  · rwa [repeat_step] at h
  · rwa [repeat_step] at h
  obtain ⟨_,_,_,_,(⟨u,v,_⟩|⟨u,v,_⟩)⟩ := h <;> exact (v u).elim

end Ferrers.Stab
