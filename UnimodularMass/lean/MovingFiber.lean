import MovingModel
/-! Count the original points once, retaining weights on both slacks. -/
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Moving
open Laminar Hierarchy
variable {n r : ℕ} {A : Mat r n}

open Counting
variable {J : Fin n → Set ℤ} {d : Vec (width r n)} {x : Vec n} {l u : Vec n}

def intervals (J : Fin n → Set ℤ) :=
  pack J (fun _ : Fin n => Set.Ici 0) (fun _ => Set.Ici 0)

open Classical in
def allowed (A : Mat r n) (J : Fin n → Set ℤ) (d : Vec (width r n)) :=
  (fiber A (Icc (low d) (high d)) (val d)).filter fun x => ∀ i, x i ∈ J i

theorem inAllowed : x ∈ allowed A J d ↔
    ((low d ≤ x ∧ x ≤ high d) ∧ A *ᵥ x = val d) ∧ ∀ i, x i ∈ J i := by
  classical
  simp only [allowed,fiber,mem_filter,mem_Icc]

theorem inIntervals :
    (∀ i, lift x l u i ∈ intervals J i) ↔ ((l ≤ x ∧ x ≤ u) ∧ ∀ i, x i ∈ J i) := by
  constructor
  · intro h
    have hl (i : Fin n) := h (Fin.natAdd n (Fin.castAdd n i))
    have hu (i : Fin n) := h (Fin.natAdd n (Fin.natAdd n i))
    have hd (i : Fin n) := h (Fin.castAdd (n+n) i)
    simp only [lift,intervals,pack,Fin.addCases_left,Fin.addCases_right,Set.mem_Ici,Pi.sub_apply,
      sub_nonneg] at hl hu hd
    exact ⟨⟨hl,hu⟩,hd⟩
  rintro ⟨⟨hl,hu⟩,hd⟩ i
  cases i using Fin.addCases with
  | left j => simpa only [lift,intervals,pack,Fin.addCases_left] using hd j
  | right j =>
    cases j using Fin.addCases with
    | left k =>
      simp only [lift,intervals,pack,Fin.addCases_right,Fin.addCases_left,Set.mem_Ici,
        Pi.sub_apply,sub_nonneg]
      exact hl k
    | right k =>
      simp only [lift,intervals,pack,Fin.addCases_right,Set.mem_Ici,Pi.sub_apply,sub_nonneg]
      exact hu k

theorem lifted (h : x ∈ allowed A J d) :
    lift x (low d) (high d) ∈ points (matrix A) (intervals J) d := by
  obtain ⟨⟨h,e⟩,a⟩ := inAllowed.mp h
  exact ⟨inIntervals.mpr ⟨h,a⟩,by rw [liftEq,e,repack]⟩

theorem projected {w : Vec (width n n)} (h : w ∈ points (matrix A) (intervals J) d) :
    val w ∈ allowed A J d ∧ lift (val w) (low d) (high d) = w := by
  obtain ⟨e,g⟩ := eqLift h.2
  have a : ∀ i, lift (val w) (low d) (high d) i ∈ intervals J i := by rw [g]; exact h.1
  exact ⟨inAllowed.mpr ⟨⟨(inIntervals.mp a).1,e⟩,(inIntervals.mp a).2⟩,g⟩

theorem liftIff :
    lift x (low d) (high d) ∈ points (matrix A) (intervals J) d ↔ x ∈ allowed A J d := by
  refine ⟨fun h => ?_,lifted⟩
  simpa only [lift,valPack] using (projected h).1

end Mass.Moving
