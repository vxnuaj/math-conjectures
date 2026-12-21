import ForkTree
/-! Node constraints on the indicators of upward rounding. At an integer
mean the larger state is allowed provisionally. It will have mass zero. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
variable {I : Type} [DecidableEq I] {U V A X Y : Finset I} {F G : Finset (Fork I)}
  {z : I → ℝ} {b : ℤ}

def value (z : I → ℝ) (A : Finset I) := ∑ i ∈ A, z i

def read (x : I → ℤ) (A : Finset I) := ∑ i ∈ A, x i

def carry (z : I → ℝ) (U V : Finset I) :=
  ⌊value z (U ∪ V)⌋ - ⌊value z U⌋ - ⌊value z V⌋

def bit (X : Finset I) (i : I) : ℤ := if i ∈ X then 1 else 0

def decode (z : I → ℝ) (X : Finset I) (i : I) := ⌊z i⌋ + bit X i

def state (z : I → ℝ) (X A : Finset I) := read (decode z X) A - ⌊value z A⌋

def two : Finset ℤ := {0,1}

def paths (z : I → ℝ) (U : Finset I) (F : Finset (Fork I)) (b : ℤ) :=
  U.powerset.filter fun X => state z X U = b ∧ ∀ A ∈ nodes U F, state z X A ∈ two

theorem binary : b ∈ two ↔ b = 0 ∨ b = 1 := by simp [two]

theorem bounds : b ∈ two ↔ 0 ≤ b ∧ b ≤ 1 := by rw [binary]; omega

theorem value_union (d : Disjoint U V) (z : I → ℝ) :
    value z (U ∪ V) = value z U + value z V := sum_union d

theorem read_union (d : Disjoint U V) (x : I → ℤ) :
    read x (U ∪ V) = read x U + read x V := sum_union d

theorem carryTwo (d : Disjoint U V) (z : I → ℝ) : carry z U V ∈ two := by
  rw [bounds,carry]
  have a := Int.floor_le (value z U)
  have c := Int.floor_le (value z V)
  have a' := Int.lt_floor_add_one (value z U)
  have c' := Int.lt_floor_add_one (value z V)
  rw [value_union d]
  have l := Int.le_floor.mpr (show ((⌊value z U⌋ + ⌊value z V⌋ : ℤ) : ℝ) ≤
      value z U + value z V by push_cast; linarith)
  have u := Int.floor_lt.mpr (show value z U + value z V <
      ((⌊value z U⌋ + ⌊value z V⌋ + 2 : ℤ) : ℝ) by push_cast; linarith)
  omega

theorem bitSum (X A : Finset I) : read (bit X) A = ((X ∩ A).card : ℤ) := by
  simp [read,bit,inter_comm]

theorem read_decode (z : I → ℝ) (X A : Finset I) :
    read (decode z X) A = read (fun i => ⌊z i⌋) A + ((X ∩ A).card : ℤ) := by
  rw [← bitSum]
  exact sum_add_distrib

theorem state_on (e : ∀ i ∈ A, i ∈ X ↔ i ∈ Y) (z : I → ℝ) :
    state z X A = state z Y A := by
  rw [state,state,read,read]
  exact congrArg (· - _) (sum_congr rfl fun i hi => by simp only [decode,bit,e i hi])

theorem state_leaf (z : I → ℝ) (X : Finset I) (i : I) : state z X {i} = bit X i := by
  simp [state,value,read,decode]

theorem state_union (d : Disjoint U V) (z : I → ℝ) (X : Finset I) :
    state z X (U ∪ V) = state z X U + state z X V - carry z U V := by
  simp only [state,read_union d,carry]
  ring

theorem mem_paths : X ∈ paths z U F b ↔
    X ⊆ U ∧ state z X U = b ∧ ∀ A ∈ nodes U F, state z X A ∈ two := by
  simp only [paths,mem_filter,mem_powerset]

theorem tipZero (z : I → ℝ) (i : I) : paths z {i} ∅ 0 = {∅} := by
  ext X
  rw [mem_paths,mem_singleton,leafNodes]
  constructor
  · rintro ⟨s,e,_⟩
    rw [state_leaf] at e
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    rw [mem_singleton.mp (s hj)] at hj
    simp [bit,hj] at e
  · rintro rfl
    simp [state_leaf,bit,two]

theorem tipOne (z : I → ℝ) (i : I) : paths z {i} ∅ 1 = {{i}} := by
  ext X
  rw [mem_paths,mem_singleton,leafNodes]
  constructor
  · rintro ⟨s,e,_⟩
    apply Subset.antisymm s
    rw [state_leaf] at e
    simpa [bit] using e
  · rintro rfl
    simp [state_leaf,bit,two]

end Mass.Hierarchy
