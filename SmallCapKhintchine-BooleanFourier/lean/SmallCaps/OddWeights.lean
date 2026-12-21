import SmallCaps.OddMatch

noncomputable section
namespace SmallCaps.OddLaw
open SmallCaps.Switch Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h s v c : ℝ} {w : ℕ → ℝ}

/-! A class of measures on the positive odd grid.
Only values of the mass function on [0,l] matter. -/
def node (j : ℕ) := (oddIdx j:ℝ)^2

theorem node_zero : node 0 = 1 := by simp [node,oddIdx]
theorem node_step (j : ℕ) : node (j+1)-node j = 8*((j:ℝ)+1) := by
  unfold node oddIdx
  push_cast
  ring

theorem node_mono : StrictMono node := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [← sub_pos,node_step]
  positivity

theorem node_unit (j : ℕ) : 1 ≤ node j :=
  node_zero.ge.trans (node_mono.monotone (Nat.zero_le j))

def edge (w : ℕ → ℝ) (j : ℕ) := (log (w (j+1))-log (w j))/(node (j+1)-node j)

structure Law (l : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ j, j ≤ l → 0 < w j
  shape : AntitoneOn (edge w) (Set.Iio l)

def damp (w : ℕ → ℝ) (a : ℝ) (j : ℕ) := w j*exp (-a*node j)

theorem edge_damp (hw : Law l w) (a : ℝ) (hj : j < l) :
    edge (damp w a) j = edge w j-a := by
  unfold edge damp
  rw [log_mul (hw.pos _ hj).ne' (exp_pos _).ne',log_mul (hw.pos _ hj.le).ne'
    (exp_pos _).ne',log_exp,log_exp]
  have := sub_pos.mpr (node_mono (Nat.lt_succ_self j))
  field_simp
  ring

theorem Law.damp (hw : Law l w) (a : ℝ) : Law l (damp w a) := by
  refine ⟨fun j hj => mul_pos (hw.pos j hj) (exp_pos _),?_⟩
  intro i hi j hj h
  rw [edge_damp hw a hi,edge_damp hw a hj]
  exact sub_le_sub (hw.shape hi hj h) le_rfl

def raw (l : ℕ) (w : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range (l+1), (node j)^k*w j

theorem Law.raw_pos (hw : Law l w) (k : ℕ) : 0 < raw l w k := by
  unfold raw
  apply sum_pos _ (nonempty_range_iff.mpr (by omega))
  intro j hj
  exact mul_pos (pow_pos (zero_lt_one.trans_le (node_unit j)) k)
    (hw.pos j (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem Law.raw_grows (hw : Law l w) (hl : 0 < l) : raw l w 0 < raw l w 1 := by
  apply sum_lt_sum
  · intro j hj
    rw [pow_zero,pow_one]
    exact mul_le_mul_of_nonneg_right (node_unit j)
      (hw.pos j (Nat.le_of_lt_succ (mem_range.mp hj))).le
  refine ⟨1,mem_range.mpr (by omega),?_⟩
  rw [pow_zero,pow_one]
  exact mul_lt_mul_of_pos_right (node_zero.ge.trans_lt (node_mono (by decide))) (hw.pos 1 hl)

end SmallCaps.OddLaw

