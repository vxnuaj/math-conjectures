import Extension

open Finset Function
open scoped Classical
namespace Ferrers.Stab

variable {I : Type} [DecidableEq I] {V : I → Type} {P : Rel V}

/-- At each label of axis i use a monotone Boolean function of the old line.
Monotonicity is required by the preservation theorem below. -/
def extend (i : I) (F : V i → (V i → Prop) → Prop) (P : Rel V) : Rel V :=
  fun x => F (x i) (fun a => P (Function.update x i a))

theorem extend_mono (i : I) {F : V i → (V i → Prop) → Prop}
    (hF : ∀ a, Monotone (F a)) : Monotone (extend i F (V := V)) := by
  intro A B h x
  exact hF _ (show (fun a => A (update x i a)) ≤ (fun a => B (update x i a)) from
    fun a => h _)

theorem line_comparable {s : Finset I} (sq : Squares s P)
    (i j : I) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j)
    (c d : V j) (x : Point V) :
    let C := fun a => P (update (update x j c) i a)
    let D := fun a => P (update (update x j d) i a)
    C ≤ D ∨ D ≤ C := by
  intro C D
  by_contra! h
  simp only [Pi.le_def, le_Prop_eq, not_forall, C, D] at h
  obtain ⟨⟨a,ha,hb⟩,⟨b,hc,hd⟩⟩ := h
  exact unmixed sq hi (mem_erase.mpr ⟨ne.symm,hj⟩) a b x ⟨c,d,ha,hd,hc,hb⟩

theorem extend_step {s : Finset I} (sq : Squares s P)
    (i : I) {F : V i → (V i → Prop) → Prop} (hF : ∀ a, Monotone (F a))
    (q : Bool) (j : I) (c d : V j) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    step q j c d (extend i F P) = extend i F (step q j c d P) := by
  funext x
  let C := fun a => P (update (update x j c) i a)
  let D := fun a => P (update (update x j d) i a)
  have co : C ≤ D ∨ D ≤ C := line_comparable sq i j hi hj ne c d x
  simp only [step,extend,update_of_ne ne, update_comm ne]
  cases q
  · change (F (x i) C ∨ F (x i) D) = F (x i) (C ⊔ D)
    change F (x i) C ⊔ F (x i) D = _
    rcases co with cd|dc
    · rw [sup_eq_right.mpr cd, sup_eq_right.mpr (hF _ cd)]
    rw [sup_eq_left.mpr dc, sup_eq_left.mpr (hF _ dc)]
  change (F (x i) C ∧ F (x i) D) = F (x i) (C ⊓ D)
  change F (x i) C ⊓ F (x i) D = _
  rcases co with cd|dc
  · rw [inf_eq_left.mpr cd, inf_eq_left.mpr (hF _ cd)]
  rw [inf_eq_right.mpr dc, inf_eq_right.mpr (hF _ dc)]

def combineAt {X : Type} (F : X → (X → Prop) → Prop) (q : Bool)
    (a b : X) : X → (X → Prop) → Prop :=
  fun _ w => if q then F a w ∧ F b w else F a w ∨ F b w

theorem combineAt_mono {X : Type} {F : X → (X → Prop) → Prop}
    (hF : ∀ a, Monotone (F a)) (q : Bool) (a b : X) :
    ∀ z, Monotone (combineAt F q a b z) := by
  intro z u v h
  cases q
  · exact Or.imp (hF a h) (hF b h)
  exact And.imp (hF a h) (hF b h)

theorem step_extend_same (i : I) (F : V i → (V i → Prop) → Prop)
    (q : Bool) (a b : V i) : step q i a b (extend i F P) =
    extend i (combineAt F q a b) P := by
  funext x
  simp [step,extend,combineAt]

theorem extend_squares {s : Finset I} (i : I)
    (F : V i → (V i → Prop) → Prop) (hF : ∀ a, Monotone (F a))
    (hP : Ample (insert i s) P) : Squares s (extend i F P) := by
  intro j k hj hk ne a b c d
  have hi := mem_insert_self i s
  have hjs := mem_insert_of_mem (b := i) hj
  have hks := mem_insert_of_mem (b := i) hk
  by_cases ij : i = j
  · subst j
    rw [extend_step hP.squares i hF false k c d hi hks ne,
        step_extend_same,step_extend_same,
        extend_step hP.squares i (combineAt_mono hF true a b) false k c d hi hks ne]
  by_cases ik : i = k
  · subst k
    rw [step_extend_same,extend_step hP.squares i hF true j a b hi hjs ij,
        step_extend_same,
        extend_step hP.squares i (combineAt_mono hF false c d) true j a b hi hjs ij]
  rw [extend_step hP.squares i hF false k c d hi hks ik,
      extend_step hP.squares i hF true j a b hi hjs ij,
      extend_step (hP.reduce false k c d hks).squares i hF true j a b
        (mem_erase.mpr ⟨ik,hi⟩) (mem_erase.mpr ⟨ne,hjs⟩) ij,
      extend_step (hP.reduce true j a b hjs).squares i hF false k c d
        (mem_erase.mpr ⟨ij,hi⟩) (mem_erase.mpr ⟨ne.symm,hks⟩) ik]
  exact extend_mono i hF (hP.squares j k hjs hks ne a b c d)

theorem extend_ample_on {s : Finset I} (i : I) (F : V i → (V i → Prop) → Prop)
    (hF : ∀ a, Monotone (F a)) (hP : Ample (insert i s) P) : Ample s (extend i F P) := by
  induction s using Finset.strongInductionOn generalizing F P with
  | _ s ih =>
    refine ample_iff.mpr ⟨extend_squares i F hF hP,?_⟩
    intro q j a b hj
    by_cases ne : i = j
    · subst j
      rw [step_extend_same]
      apply ih _ (erase_ssubset hj) _ (combineAt_mono hF q a b)
      rwa [insert_erase hj, ← insert_eq_of_mem hj]
    have hjs := mem_insert_of_mem (b := i) hj
    rw [extend_step hP.squares i hF q j a b (mem_insert_self ..) hjs ne]
    apply ih _ (erase_ssubset hj) F hF
    simpa only [erase_insert_of_ne ne] using hP.reduce q j a b hjs

variable [Fintype I]

theorem extend_ample (i : I) (F : V i → (V i → Prop) → Prop)
    (hF : ∀ a, Monotone (F a)) (hP : Ample Finset.univ P) :
    Ample Finset.univ (extend i F P) := by
  exact extend_ample_on i F hF (by simpa using hP)

omit [Fintype I] in
theorem from_intervals {s : Finset I} (h : ∀ x y, ¬failed s P x y) :
    Ample s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    simp only [failed,not_not] at h
    apply ample_iff.mpr
    constructor
    · intro i j hi hj ne a b c d x
      let u := update (update x j c) i a
      let v := update (update x j d) i b
      let z : Point (Bits I) := fun _ => false
      have e (r t : Bool) : pick u v (update (update z j t) i r) =
          update (update x j (if t then d else c)) i (if r then b else a) := by
        funext k
        by_cases ki : k = i
        · subst k; simp [pick,u,v]
        by_cases kj : k = j
        · subst k; simp [pick,u,v,ne.symm]
        simp [pick,u,v,z,ki,kj]
      have w := (h u v).squares i j hi hj ne false true false true z
      simpa only [step, Bool.false_eq_true, ↓reduceIte, update_comm ne,e] using w
    intro q i a b hi
    apply ih _ (erase_ssubset hi)
    intro x y
    apply not_not.mpr
    let u := update x i a
    let v := update y i b
    have e (z : Point (Bits I)) (r : Bool) : pick u v (update z i r) =
        update (pick x y z) i (if r then b else a) := by
      funext k
      by_cases eq : k = i
      · subst k; simp [pick,u,v]
      simp [pick,u,v,eq]
    have eq : step q i false true (fun z : Point (Bits I) => P (pick u v z)) =
        (fun z => step q i a b P (pick x y z)) := by
      funext z
      simp [step,e]
    rw [← eq]
    exact (h u v).reduce q i false true hi

theorem of_boxes (h : ∀ x y, ¬failed Finset.univ P x y) : Ample Finset.univ P :=
  from_intervals h

theorem on_map (f : ∀ i, V i → V i)
    (h : ∀ x y : Point V, ¬failed Finset.univ P (fun i => f i (x i)) (fun i => f i (y i))) :
    Ample Finset.univ (V := V) (fun x => P (fun i => f i (x i))) := by
  apply of_boxes
  intro x y
  have e (z : Point (Bits I)) : (fun i => f i (pick x y z i)) =
      pick (fun i => f i (x i)) (fun i => f i (y i)) z := by
    funext i; cases e : z i <;> simp [pick,e]
  unfold failed
  simp_rw [e]
  exact h x y

end Ferrers.Stab
