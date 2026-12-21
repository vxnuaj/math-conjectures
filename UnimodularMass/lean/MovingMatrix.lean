import MovingBlocks
/-! On the augmented fiber the slacks are determined by the primary
coordinates and the two integer endpoints. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}

def lift (x l u : Vec n) := pack x (x-l) (u-x)

def matrix (A : Mat r n) : Mat (width r n) (width n n) :=
  asMatrix (fun w => pack (A *ᵥ val w) (val w - low w) (val w + high w))
    (by
      intro x y
      rw [packAdd,show val (x+y) = val x + val y from rfl,
        show low (x+y) = low x + low y from rfl,show high (x+y) = high x + high y from rfl,
        mulVec_add]
      congr 1 <;> abel)

theorem equations (A : Mat r n) (w : Vec (width n n)) : matrix A *ᵥ w =
    pack (A *ᵥ val w) (val w - low w) (val w + high w) :=
  asMatrixApply _ _ _

theorem liftEq (A : Mat r n) (x l u : Vec n) :
    matrix A *ᵥ lift x l u = pack (A *ᵥ x) l u := by
  rw [equations,lift,valPack,lowPack,highPack,sub_sub_cancel,add_sub_cancel]

theorem inject (l u : Vec n) : Function.Injective (fun x => lift x l u) := by
  intro x y e
  have k := congrArg val e
  simpa only [lift,valPack] using k

theorem eqLift {w : Vec (width n n)} {d : Vec (width r n)} (h : matrix A *ᵥ w = d) :
    A *ᵥ val w = val d ∧ lift (val w) (low d) (high d) = w := by
  rw [← h,equations,valPack,lowPack,highPack,lift,sub_sub_cancel,add_sub_cancel_left,repack]
  exact ⟨rfl,rfl⟩

def back (T : Mat n r) : Mat (width n n) (width r n) :=
  asMatrix (fun d => lift (T *ᵥ val d) (low d) (high d)) (by
    intro x y
    rw [lift,lift,lift,packAdd,show val (x+y) = val x + val y from rfl,
      show low (x+y) = low x + low y from rfl,show high (x+y) = high x + high y from rfl,
      mulVec_add]
    congr 1 <;> abel)

theorem backApply (T : Mat n r) (d : Vec (width r n)) :
    back T *ᵥ d = lift (T *ᵥ val d) (low d) (high d) := asMatrixApply _ _ _

end Mass.Moving
