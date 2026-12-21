import Ferrers.Bridge

/-!
# A boundary basis with a unimodular minor

Fix a distinguished tuple `o`. The columns with a distinguished label form
an integral basis. We exhibit a triangular minor in the original ridge
coordinates and express the remaining columns by products of differences.
-/

open Matrix Finset Function Module
open scoped Classical
noncomputable section
namespace Ferrers.Enumeration
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (o : Point V)

/-- Tuples without any distinguished label. -/
def interior : Rel V := fun x => ∀ i, x i ≠ o i

/-- Tuples with at least one distinguished label. -/
def shell := univ.filter (fun x => ¬interior o x)

omit [∀ i, DecidableEq (V i)] in
theorem mem_shell (x : Point V) : x ∈ shell o ↔ ¬interior o x := by
  simp [shell]

theorem first_exists (u : I → ℕ) (x : shell o) :
    ∃ i, x.val i = o i ∧ ∀ j, x.val j = o j → u i ≤ u j := by
  let s := univ.filter fun i => x.val i = o i
  have h : s.Nonempty := by
    have h := (mem_shell o _).mp x.property
    unfold interior at h
    push Not at h
    simpa [s, Finset.Nonempty] using h
  obtain ⟨i, hi, he⟩ := s.exists_min_image u h
  exact ⟨i, (mem_filter.mp hi).2, fun j hj => he j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

/-- For an injective order parameter this is the first distinguished color. -/
def first (u : I → ℕ) (x : shell o) : I := (first_exists o u x).choose

def chosenRidge (u : I → ℕ) (x : shell o) : Ridge V :=
  ⟨first o u x, Law.line (first o u x) x.val⟩

def chosenMinor (u : I → ℕ) (R : Type) [Zero R] [One R] : Matrix (shell o) (shell o) R :=
  Matrix.of fun x y => Ferrers.col R y.val (chosenRidge o u x)

theorem first_le (u : I → ℕ) (x y : shell o)
    (h : Law.line (first o u x) y.val = Law.line (first o u x) x.val) :
    u (first o u x) ≤ u (first o u y) := by
  by_cases he : first o u y = first o u x
  · exact le_of_eq (congrArg u he.symm)
  have h' : y.val (first o u y) = x.val (first o u y) := congrFun h ⟨_,he⟩
  exact (first_exists o u x).choose_spec.2 _
    (h'.symm.trans (first_exists o u y).choose_spec.1)

theorem same_first (u : I → ℕ) (x y : shell o)
    (he : first o u y = first o u x)
    (h : Law.line (first o u x) y.val = Law.line (first o u x) x.val) :
    x = y := by
  apply Subtype.ext
  funext j
  by_cases hj : j = first o u x
  · have hx : x.val (first o u x) = o (first o u x) := (first_exists o u x).choose_spec.1
    have hy : y.val (first o u y) = o (first o u y) := (first_exists o u y).choose_spec.1
    rw [he] at hy
    rw [hj, hx, hy]
  · exact (congrFun h ⟨j,hj⟩).symm

/-- With the same order on columns and completed ridges, every diagonal
block is an identity and the blocks below the diagonal vanish. -/
theorem chosen_det (u : I → ℕ) (hu : Injective u) (R : Type) [CommRing R] :
    (chosenMinor o u R).det = 1 := by
  let b := fun x => u (first o u x)
  have ht : (chosenMinor o u R).BlockTriangular b := by
    intro x y h
    exact if_neg fun e => (not_le_of_gt h) (first_le o u x y e)
  rw [ht.det]
  refine prod_eq_one fun a _ => ?_
  have eq : (chosenMinor o u R).toSquareBlock b a = 1 := by
    ext x y
    rw [one_apply]
    by_cases h : x = y
    · subst y
      exact (if_pos rfl).trans (if_pos rfl).symm
    · rw [if_neg h]
      exact if_neg fun e => h (Subtype.ext (same_first o u x.val y.val
        (hu (y.property.trans x.property.symm)) e))
  rw [eq, det_one]

theorem shell_independent (R : Type) [CommRing R] [IsDomain R] :
    LinearIndependent R (fun x : shell o => Ferrers.col R x.val) := by
  let u := fun i => (Fintype.equivFin I i).val
  have hu : Injective u := Fin.val_injective.comp (Fintype.equivFin I).injective
  apply LinearIndependent.of_comp (LinearMap.funLeft R R (chosenRidge o u))
  exact linearIndependent_cols_of_det_ne_zero
    (show (chosenMinor o u R).det ≠ 0 by rw [chosen_det o u hu]; exact one_ne_zero)

/-- Coefficient of `y` in the tensor of coordinate differences attached to `x`. -/
def difference (R : Type) [CommRing R] (x y : Point V) : R :=
  ∏ i, ((if y i = x i then 1 else 0) - (if y i = o i then 1 else 0))

omit [DecidableEq I] [∀ i, Fintype (V i)] in
theorem difference_interior (R : Type) [CommRing R] (x y : Point V)
    (hy : interior o y) :
    difference o R x y = if y = x then 1 else 0 := by
  unfold difference
  split
  · next h =>
    subst x
    exact prod_eq_one fun i _ => by simp [hy i]
  · next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hi, hy i])

theorem difference_boundary (R : Type) [CommRing R] (x : Point V) :
    ∑ y, difference o R x y • Ferrers.col R y = 0 := by
  funext ⟨i,l⟩
  let e := Equiv.piSplitAt i V
  have line (a : V i) (k : (j : {p // p ≠ i}) → V j.val) :
      Law.line i (e.symm (a,k)) = k := congrArg Prod.snd (e.apply_symm_apply (a,k))
  have at_i (a : V i) : e.symm (a,l) i = a := congrArg Prod.fst (e.apply_symm_apply (a,l))
  rw [Finset.sum_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, smul_eq_mul, Ferrers.col, line, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true, Pi.zero_apply]
  let g (j : I) (a : V j) : R :=
    (if a = x j then 1 else 0) - (if a = o j then 1 else 0)
  let c := ∏ j ∈ univ.erase i, g j (e.symm (o i,l) j)
  have fact (a : V i) : difference o R x (e.symm (a,l)) = g i a * c := by
    change (∏ j, g j (e.symm (a,l) j)) = _
    rw [← mul_prod_erase _ _ (mem_univ i), at_i]
    congr 1
    refine prod_congr rfl fun j hj => congrArg (g j) ?_
    exact (congrFun (line a l) ⟨j,(mem_erase.mp hj).1⟩).trans
      (congrFun (line (o i) l) ⟨j,(mem_erase.mp hj).1⟩).symm
  simp [fact, ← sum_mul, g, sum_sub_distrib]

/-- Each remaining column has an expansion in the chosen columns, with
integer coefficients when `R = ℤ`. -/
theorem shell_span (R : Type) [CommRing R] :
    Submodule.span R (Ferrers.col R '' (shell o : Set (Point V))) =
    Submodule.span R (Set.range (Ferrers.col (V := V) R)) := by
  refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  let L := Submodule.span R (Ferrers.col R '' (shell o : Set (Point V)))
  have mem (y : Point V) (hy : y ∈ shell o) : Ferrers.col R y ∈ L :=
    Submodule.subset_span ⟨y,hy,rfl⟩
  by_cases h : interior o x
  · have eq := difference_boundary o R x
    rw [← sum_erase_add _ _ (mem_univ x), difference_interior o R x x h,
      if_pos rfl, one_smul, add_eq_zero_iff_eq_neg'] at eq
    rw [eq]
    apply L.neg_mem
    refine L.sum_mem fun y hy => ?_
    by_cases he : interior o y
    · rw [difference_interior o R x y he, if_neg (mem_erase.mp hy).1, zero_smul]
      exact L.zero_mem
    · exact L.smul_mem _ (mem y ((mem_shell o y).mpr he))
  · exact mem x ((mem_shell o x).mpr h)

theorem shell_tree : Tree (shell o) :=
  ⟨shell_independent o ℚ, shell_span o ℚ⟩

theorem shell_index : index (shell o) = 1 := by
  unfold index
  rw [shell_span o ℤ, AddSubgroup.relIndex_self]

theorem shell_unique {T : Finset (Point V)} (ht : Tree T)
    (h : ∀ x ∈ T, ¬interior o x) : T = shell o := by
  let b := Module.Free.chooseBasis ℤ (lattice V)
  exact eq_of_subset_of_card_le (fun x hx => (mem_shell o x).mpr (h x hx))
    (by rw [size_tree b ht, size_tree b (shell_tree o)])

theorem shell_mass (w : ∀ i, V i → ℝ) :
    mass w (interior o) = ∏ x ∈ shell o, ∏ i, w i (x i) := by
  unfold mass
  rw [sum_eq_single_of_mem (shell o) (mem_univ _)]
  · rw [if_pos ⟨shell_tree o, fun x hx => (mem_shell o x).mp hx⟩, shell_index]
    simp
  · intro T _ hne
    exact if_neg fun h => hne (shell_unique o h.1 h.2)

end Ferrers.Enumeration
