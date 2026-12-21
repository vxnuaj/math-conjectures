import Signed.Top

/-! The two families of cofaces of a twice-deleted face and their signs. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

/-- Fill the missing color `j`, leaving `i` absent. -/
def extend (i j : I) (x : Point V) (a : V j) := lineRidge i (update x j a)

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] in
theorem extend_injective {i j : I} (h : i ≠ j) (x : Point V) :
    Injective (extend i j x) := by
  intro a b he
  have he' : Law.line i (update x j a) = Law.line i (update x j b) :=
    eq_of_heq (Sigma.mk.inj he).2
  have := congrFun he' ⟨j,h.symm⟩
  simpa [Law.line] using this

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem pair_update (i j : I) (x : Point V) (a : V j) :
    pairFace i j (update x j a) = pairFace i j x := by
  apply face_eq_iff.mpr
  exact fun _ hk => update_of_ne (mem_erase.mp hk).1 _ _

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem extend_repr (i j : I) (x y : Point V)
    (h : pairFace i j x ⊆ face (univ.erase i) y) :
    lineRidge i y = extend i j x (y j) := by
  have he : Law.line i y = Law.line i (update x j (y j)) := by
    funext k
    change y k.val = update x j (y j) k.val
    by_cases hj : k.val = j
    · rw [hj,update_self]
    · rw [update_of_ne hj]
      have hk := mem_erase.mpr ⟨hj,mem_erase.mpr ⟨k.property,mem_univ _⟩⟩
      exact (mem_face.mp (h (mem_face.mpr ⟨hk,rfl⟩))).2
  rw [extend,lineRidge,lineRidge,he]

omit [∀ i, Fintype (V i)] in
theorem pair_cofaces {i j : I} (x : Point V) (r : Ridge V)
    (h : pairFace i j x ⊆ ridgeSet r) :
    (∃ a, r = extend i j x a) ∨ (∃ a, r = extend j i x a) := by
  obtain ⟨k,y,rfl⟩ := ridge_repr r
  rw [ridge_line] at h
  by_cases hi : k = i
  · subst k
    exact Or.inl ⟨y j,extend_repr i j x y h⟩
  by_cases hj : k = j
  · subst k
    rw [pair_swap] at h
    exact Or.inr ⟨y i,extend_repr j i x y h⟩
  have hk := mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩
  exact (notMem_erase _ _ (mem_face.mp (h (mem_face.mpr ⟨hk,rfl⟩))).1).elim

variable (e : I ≃ Fin (Fintype.card I)) (R : Type) [CommRing R]

omit [∀ i, Fintype (V i)] in
theorem incidence_extend {i j : I} (h : i ≠ j) (x : Point V) (a : V j) :
    incidence e R (ridgeSet (extend i j x a)) (pairFace i j x) =
      sign e R (univ.erase i) j := by
  rw [extend,ridge_line,← pair_update i j x a]
  exact incidence_face e R _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩)

/-- Only the two disjoint families of one-vertex extensions contribute. -/
theorem coface_sum {i j : I} (h : i ≠ j) (x : Point V) (f : Ridge V → R) :
    ∑ r, f r * incidence e R (ridgeSet r) (pairFace i j x) =
      (∑ a, f (extend i j x a)) * sign e R (univ.erase i) j +
      (∑ b, f (extend j i x b)) * sign e R (univ.erase j) i := by
  let g := fun r => f r * incidence e R (ridgeSet r) (pairFace i j x)
  let A := univ.image (extend i j x)
  let B := univ.image (extend j i x)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro r ha hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,he⟩ := mem_image.mp hb
    exact h (congrArg Sigma.fst he.symm)
  have sub : (∑ r ∈ A ∪ B, g r) = ∑ r, g r := by
    apply sum_subset (subset_univ _)
    intro r _ hn
    have hno : ¬ pairFace i j x ⊆ ridgeSet r := by
      intro hs
      rcases pair_cofaces x r hs with ⟨a,rfl⟩ | ⟨b,rfl⟩
      · exact hn (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
      · exact hn (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    unfold g
    rw [incidence_zero e R hno,mul_zero]
  change (∑ r, g r) = _
  rw [← sub,sum_union dis,sum_image (extend_injective h x).injOn,
    sum_image (extend_injective h.symm x).injOn,sum_mul,sum_mul]
  congr 1
  · exact sum_congr rfl fun a _ => congrArg (_ * ·) (incidence_extend e R h x a)
  · refine sum_congr rfl fun b _ => congrArg (_ * ·) ?_
    rw [pair_swap]
    exact incidence_extend e R h.symm x b

variable [Nontrivial I] (F : Finset (Point V))

theorem next_boundary {i j : I} (h : i ≠ j) (x : Point V) (f : Chains R F (Fintype.card I - 1)) :
    differential e R F (Fintype.card I - 1) f (lower F i j h x) =
      (∑ a, f (ridge F (extend i j x a))) * sign e R (univ.erase i) j +
      (∑ b, f (ridge F (extend j i x b))) * sign e R (univ.erase j) i := by
  rw [differential_apply,← (ridgeEquiv F).sum_comp]
  exact coface_sum e R h x (fun r => f (ridge F r))

/-- The exact signed differential on the unsigned coordinates. -/
theorem signed_marginals {i j : I} (h : i ≠ j) (x : Point V) (z : Ridge V → ℤ) :
    differential e ℤ F (Fintype.card I - 1) ((toUnsigned e ℤ F).symm z) (lower F i j h x) =
      (sign e ℤ univ i * sign e ℤ (univ.erase i) j) *
        (marginal (readRidge z i) j x - marginal (readRidge z j) i x) := by
  rw [next_boundary]
  simp only [fromUnsigned_apply,extend,lineRidge,← mul_sum,marginal,readRidge]
  have he := eq_neg_of_add_eq_zero_left (sign_cancel e ℤ univ (mem_univ _)
    (mem_univ _) h.symm)
  rw [mul_comm _ (sign e ℤ (univ.erase j) i), ← mul_assoc (sign e ℤ (univ.erase j) i),
    mul_comm (sign e ℤ (univ.erase j) i), he]
  ring

/-- The signed cycle condition, expressed in ridge coordinates. -/
theorem cycle_iff (z : Ridge V → ℤ) :
    (toUnsigned e ℤ F).symm z ∈ LinearMap.ker (differential e ℤ F (Fintype.card I - 1)) ↔
      Ferrers.Cycle z := by
  rw [LinearMap.mem_ker]
  constructor
  · intro he i j h x
    have hh := congrFun he (lower F i j h x)
    rw [signed_marginals,Pi.zero_apply] at hh
    have ne : sign e ℤ univ i * sign e ℤ (univ.erase i) j ≠ 0 := by
      unfold sign
      exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ne)
  · intro hz
    funext t
    obtain ⟨i,j,h,x,rfl⟩ := lower_repr F t
    rw [signed_marginals,hz i j h x,sub_self,mul_zero,Pi.zero_apply]

omit [∀ i, Nonempty (V i)] in
/-- For two colors the ridge differential is precisely the reduced augmentation. -/
theorem two_color_augmentation (hd : Fintype.card I = 2)
    (f : Chains R F (Fintype.card I - 1)) (t : Face F (Fintype.card I - 2)) :
    differential e R F (Fintype.card I - 1) f t = ∑ s, f s := by
  have aux (n : ℕ) (hn : n = 2) (z : Chains R F (n-1)) (u : Face F (n-2)) :
      differential e R F (n-1) z u = ∑ s, z s := by
    subst n
    exact augmentation e R F z u
  exact aux _ hd f t

end Ferrers.Signed
