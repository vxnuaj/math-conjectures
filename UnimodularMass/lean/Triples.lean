import Signing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The shared binary triples of Zixuan He (2026), OpenAlex W7251176175.
The variables are the two retained coordinates of each triple, followed by
all nonnegative slacks. We prove TU by signing an arbitrary subset of columns. -/

open Matrix Finset
namespace Mass.Triples
variable {k : ℕ}

abbrev Row (k : ℕ) := Option (Fin k × Fin 6)
abbrev Col (k : ℕ) := Option (Fin k) × Fin 2
abbrev V := Fin 2 → ℤ

def vec (x : Col k → ℤ) (i : Option (Fin k)) : V := fun j => x (i,j)

def coeff (i : Option (Fin k)) (j : Fin 2) : Col k → ℤ :=
  Pi.single (i,j) 1

def B (k : ℕ) : Matrix (Row k) (Col k) ℤ := Matrix.of fun
  | none => coeff none 0 + coeff none 1
  | some (i,j) => ![coeff (some i) 0, coeff (some i) 1,
    -(coeff (some i) 0 + coeff (some i) 1),
    coeff none 0 - coeff (some i) 0, coeff none 1 - coeff (some i) 1,
    coeff (some i) 0 + coeff (some i) 1 - (coeff none 0 + coeff none 1)] j

def rhs (k : ℕ) (d r : ℤ) : Row k → ℤ
  | none => d
  | some (_,j) => ![1,1,1-r,0,0,r-d] j

theorem act0 (x : Col k → ℤ) : (B k *ᵥ x) none = x (none,0)+x (none,1) := by
  change (coeff none 0 + coeff none 1) ⬝ᵥ x = _
  simp [add_dotProduct,coeff]

theorem act (x : Col k → ℤ) (i : Fin k) (j : Fin 6) :
    (B k *ᵥ x) (some (i,j)) =
    ![x (some i,0), x (some i,1), -(x (some i,0)+x (some i,1)),
      x (none,0)-x (some i,0), x (none,1)-x (some i,1),
      x (some i,0)+x (some i,1)-(x (none,0)+x (none,1))] j := by
  change (![coeff (some i) 0, coeff (some i) 1,
    -(coeff (some i) 0 + coeff (some i) 1),
    coeff none 0 - coeff (some i) 0, coeff none 1 - coeff (some i) 1,
    coeff (some i) 0 + coeff (some i) 1 - (coeff none 0 + coeff none 1)] j : Col k → ℤ) ⬝ᵥ x = _
  fin_cases j <;> simp [coeff,add_dotProduct,neg_dotProduct,sub_dotProduct,-neg_add_rev]

def M (k : ℕ) := (B k).fromCols (1 : Matrix (Row k) (Row k) ℤ)

theorem matrixTU (k : ℕ) : (M k).IsTotallyUnimodular := by
  classical
  apply (fromCols_one_isTotallyUnimodular_iff _).mpr
  apply Signs.tu
  intro s
  let x : Col k → ℤ := fun c => if s c then
    if c.2 = 0 then (if s (none,1) ∧ ¬s (none,0) ∧ ¬s (c.1,1) then -1 else 1)
    else if s (none,0) ∧ ¬s (none,1) ∧ ¬s (c.1,0) then 1 else -1 else 0
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · unfold x; split_ifs <;> simp_all
  cases i with
  | none =>
    rw [act0]
    simp [x,abs_le]
    by_cases a : s (none,0) <;> by_cases b : s (none,1) <;> norm_num [a,b]
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [act]
    have h : |x (some i,0)| ≤ 1 ∧ |x (some i,1)| ≤ 1 ∧
        |x (some i,0)+x (some i,1)| ≤ 1 ∧
        |x (none,0)-x (some i,0)| ≤ 1 ∧ |x (none,1)-x (some i,1)| ≤ 1 ∧
        |x (some i,0)+x (some i,1)-(x (none,0)+x (none,1))| ≤ 1 := by
      simp [x,abs_le]
      by_cases a : s (none,0) <;> by_cases b : s (none,1) <;>
        by_cases c : s (some i,0) <;> by_cases d : s (some i,1) <;> norm_num [a,b,c,d]
    fin_cases j <;> simp [-neg_add_rev] <;> tauto

def admissible (d r : ℤ) (z x : V) : Prop :=
  (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0+z 1 ≤ d) ∧
  (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ -(x 0+x 1) ≤ 1-r ∧
    z 0 ≤ x 0 ∧ z 1 ≤ x 1 ∧ x 0+x 1-(z 0+z 1) ≤ r-d)

theorem feas {d r : ℤ} (hk : 0 < k) (x : Col k → ℤ) :
    (0 ≤ x ∧ B k *ᵥ x ≤ rhs k d r) ↔
      ∀ i, admissible d r (vec x none) (vec x (some i)) := by
  constructor
  · rintro ⟨h,g⟩ i
    have z := g none
    rw [act0,rhs] at z
    have h' := fun j => g (some (i,j))
    simp only [act,rhs] at h'
    have a := h' 0
    have b := h' 1
    have c := h' 2
    have e := h' 3
    have f := h' 4
    have l := h' 5
    exact ⟨⟨h _,h _,z⟩, h _,h _,a,b,c,sub_nonpos.mp e,sub_nonpos.mp f,l⟩
  · intro h
    simp only [admissible,vec] at h
    have a := (h ⟨0,hk⟩).1
    constructor
    · rintro ⟨_|i,j⟩
      · fin_cases j <;> [exact a.1; exact a.2.1]
      · fin_cases j <;> [exact (h i).2.1; exact (h i).2.2.1]
    · rintro (_|⟨i,j⟩)
      · rw [act0,rhs]; exact a.2.2
      · have v := h i
        rw [act,rhs]
        fin_cases j <;> simp <;> omega
end Mass.Triples
