import RepairPair
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable {Ω : Type} {B : Finset Ω} {p : Ω → ℝ} {t : I → ℝ} {A Z : Ω → Board J I}
  {x y : Ω} {U V : Board J I}

def error (B : Finset Ω) (p : Ω → ℝ) (t : I → ℝ) (Z : Ω → Board J I) :=
  ∑ x ∈ B, p x*loss t (Z x)

def cost (B : Finset Ω) (p : Ω → ℝ) (A Z : Ω → Board J I) :=
  ∑ x ∈ B, p x*length (Z x-A x)

def mean (B : Finset Ω) (p : Ω → ℝ) (A : Ω → Board J I) (j : J) (i : I) :=
  ∑ x ∈ B, p x*A x j i

def goal (B : Finset Ω) (p : Ω → ℝ) (A : Ω → Board J I) (i : I) :=
  ∑ x ∈ B, p x*row (A x) i

omit [Fintype I] in
theorem goalEq (B : Finset Ω) (p : Ω → ℝ) (A : Ω → Board J I) (i : I) :
    goal B p A i = row (mean B p A) i := by
  simp only [goal,row,mean,mul_sum]
  rw [sum_comm]

variable [DecidableEq Ω]
def patch (Z : Ω → Board J I) (x y : Ω) (U V : Board J I) (z : Ω) :=
  if z = x then U else if z = y then V else Z z

omit [Fintype J] [Fintype I] in
theorem patchSum (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (Z : Ω → Board J I)
    (U V : Board J I) (f : Ω → Board J I → ℝ) :
    (∑ z ∈ B, f z (patch Z x y U V z)) + (f x (Z x) + f y (Z y)) =
      (∑ z ∈ B, f z (Z z)) + (f x U + f y V) := by
  have hy' := mem_erase.mpr ⟨ne.symm,hy⟩
  have e (z) (hz : z ∈ (B.erase x).erase y) : patch Z x y U V z = Z z :=
    by simp [patch,(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).1]
  have a := sum_erase_add B (fun z => f z (patch Z x y U V z)) hx
  have b := sum_erase_add (B.erase x) (fun z => f z (patch Z x y U V z)) hy'
  rw [← a,← b,← sum_erase_add B (fun z => f z (Z z)) hx,← sum_erase_add _ _ hy']
  rw [sum_congr rfl (fun z hz => congrArg (f z) (e z hz))]
  simp [patch,ne.symm]
  ring

omit [Fintype J] [Fintype I] in
theorem patchMean (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y)
    (v : ∀ j i, p x * U j i + p y * V j i = p x * Z x j i + p y * Z y j i) :
    mean B p (patch Z x y U V) = mean B p Z := by
  ext j i
  have e := patchSum hx hy ne Z U V (fun z M => p z*M j i)
  rw [v] at e
  exact add_right_cancel e

theorem patchError (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (p : Ω → ℝ)
    (t : I → ℝ) (Z : Ω → Board J I) (U V : Board J I) :
    error B p t (patch Z x y U V) + (p x*loss t (Z x) + p y*loss t (Z y)) =
    error B p t Z + (p x*loss t U + p y*loss t V) :=
  patchSum hx hy ne Z U V (fun z M => p z*loss t M)

theorem patchCost (hx : x ∈ B) (hy : y ∈ B) (ne : x ≠ y) (p : Ω → ℝ)
    (A Z : Ω → Board J I) (U V : Board J I) :
    cost B p A (patch Z x y U V) + (p x*length (Z x-A x) + p y*length (Z y-A y)) =
    cost B p A Z + (p x*length (U-A x) + p y*length (V-A y)) :=
  patchSum hx hy ne Z U V (fun z M => p z*length (M-A z))
end Mass.Repair
