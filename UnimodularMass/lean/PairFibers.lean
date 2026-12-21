import BasisFormula
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Examples.Pairs
open Counting Rays Discrete
variable {r : ℕ}

def matrix (r : ℕ) := extend (1 : Mat r r)
def dom (r : ℕ) : Fin (r+r) → Set ℤ := fun _ => Set.Ici 0
def target (r B : ℕ) : Vec r := fun _ => B
def f (i : Fin r) : Fin (r+r) := finSumFinEquiv (.inl i : Fin r ⊕ Fin r)
def s (i : Fin r) : Fin (r+r) := finSumFinEquiv (.inr i : Fin r ⊕ Fin r)

theorem tu (r : ℕ) : (matrix r).IsTotallyUnimodular := by
  apply extendTU
  exact (emptyCols_isTotallyUnimodular (0 : Mat r 0)).fromCols_one.submatrix id Sum.inr

theorem acts (x : Vec (r+r)) (i : Fin r) :
    (matrix r *ᵥ x) i = x (f i) + x (s i) := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (finSumFinEquiv (m := r) (n := r)),
    Fintype.sum_sum_type]
  simp only [matrix,extend,submatrix_apply,Equiv.symm_apply_apply]
  simp [Matrix.one_apply,f,s]

theorem realActs (x : Param (r+r)) (i : Fin r) :
    (liftA (matrix r) *ᵥ x) i = x (f i) + x (s i) := by
  rw [mulVec,dotProduct,← Equiv.sum_comp (finSumFinEquiv (m := r) (n := r)),
    Fintype.sum_sum_type]
  simp only [liftA,matrix,extend,Matrix.map_apply,submatrix_apply,Equiv.symm_apply_apply]
  simp [Matrix.one_apply,f,s]

def fill (B : ℕ) (u : Vec r) : Vec (r+r) :=
  fun k => Sum.elim u (fun i => (B:ℤ)-u i) (finSumFinEquiv.symm k)

theorem fillF (B : ℕ) (u : Vec r) (i : Fin r) : fill B u (f i) = u i := by simp [fill,f]
theorem fillS (B : ℕ) (u : Vec r) (i : Fin r) : fill B u (s i) = (B:ℤ)-u i := by simp only [fill,s,Equiv.symm_apply_apply]; rfl

def choices (r B : ℕ) := Fintype.piFinset (fun _ : Fin r => Icc (0:ℤ) B)

theorem image (r B : ℕ) : points (matrix r) (dom r) (target r B) =
    fill B '' (↑(choices r B) : Set (Vec r)) := by
  ext x
  constructor
  · rintro ⟨h,t⟩
    have a (i : Fin r) : x (f i) + x (s i) = B := (acts x i).symm.trans (congrFun t i)
    refine ⟨fun i => x (f i),Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr
      ⟨h _,?_⟩),?_⟩
    · exact (le_add_of_nonneg_right (show 0 ≤ x (s i) from h _)).trans_eq (a i)
    funext j
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective j
    rcases i with i|i
    · exact fillF _ _ _
    change fill B _ (s i) = x (s i)
    rw [fillS,← a i,add_sub_cancel_left]
  rintro ⟨u,hu,rfl⟩
  have v (i : Fin r) : 0 ≤ u i ∧ u i ≤ B := mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := r) (n := r)).surjective j
    rcases i with i|i
    · change 0 ≤ fill B u (f i)
      rw [fillF]; exact (v i).1
    change 0 ≤ fill B u (s i)
    rw [fillS]; exact sub_nonneg.mpr (v i).2
  funext i
  rw [acts,fillF,fillS,add_sub_cancel]
  rfl

theorem exactCount (r B : ℕ) :
    (points (matrix r) (dom r) (target r B)).Finite ∧
    (points (matrix r) (dom r) (target r B)).ncard = (B+1)^r := by
  have inj : Function.Injective (fill (r := r) B) := by
    intro u v e
    ext i
    rw [← fillF B u i,e,fillF]
  rw [image,Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]
  refine ⟨(finite_toSet _).image _,?_⟩
  rw [choices,Fintype.card_piFinset]
  simp [Int.card_Icc]

end Mass.Examples.Pairs
