import SmallCaps.SwitchGrid

noncomputable section
namespace SmallCaps.Switch
open Real Finset Filter Topology MeasureTheory
variable {m n k j l : ℕ} {x y z t a b r h θ : ℝ}

/-! The absolute odd walk and a discrete integration by parts. -/

def weight (l j : ℕ) : ℝ := (2*l+1).choose (l+1+j)

theorem weight_pos (hj : j ≤ l) : 0 < weight l j :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

theorem abs_bin (l : ℕ) (f : ℝ → ℝ) :
    bin (2*l+1) (fun w => f |w|) =
      2*∑ j ∈ range (l+1), weight l j*f (point j) := by
  unfold bin
  let g := fun i : ℕ => ((2*l+1).choose i:ℝ) * f |2*i-((2*l+1:ℕ):ℝ)|
  change (∑ i ∈ range (2*l+1+1), g i) = _
  rw [show 2*l+1+1 = (l+1)+(l+1) by omega,sum_range_add,← sum_range_reflect g (l+1),two_mul]
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl
  · intro j hj
    have h : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
    have he : 2*(((l+1-1-j:ℕ):ℝ))-((2*l+1:ℕ):ℝ) = -point j := by
      rw [Nat.add_sub_cancel,Nat.cast_sub h]
      unfold point
      push_cast
      ring
    unfold g weight
    rw [he,abs_neg,abs_of_pos (point_pos j),← Nat.choose_symm (show l+1+j ≤ 2*l+1 by omega),
      show 2*l+1-(l+1+j)=l+1-1-j by omega]
  intro j _
  have he : 2*(((l+1+j:ℕ):ℝ))-((2*l+1:ℕ):ℝ) = point j := by
    unfold point
    push_cast
    ring
  unfold g weight
  rw [he,abs_of_pos (point_pos j)]

theorem abs_walk (l : ℕ) (f : ℝ → ℝ) :
    E (fun x : Cube (2*l+1) => f |walk x|) =
      (∑ j ∈ range (l+1), weight l j*f (point j)) / 2^(2*l) := by
  rw [walk_law _ (fun w => f |w|),abs_bin l f,pow_succ]
  field_simp

def flow (l j : ℕ) := weight l j*(l+1+j:ℝ)

theorem flow_next (hj : j ≤ l) : flow l (j+1) = weight l j * (l-j:ℝ) := by
  have he := Nat.choose_succ_right_eq (2*l+1) (l+1+j)
  rw [show 2*l+1-(l+1+j) = l-j by omega] at he
  unfold flow weight
  rw [← Nat.add_assoc,show ((l:ℝ)+1+↑(j+1:ℕ)) = ((l+1+j+1:ℕ):ℝ) by push_cast; ring,
    ← Nat.cast_sub hj]
  exact_mod_cast he

theorem weight_center (l : ℕ) : weight l 0 / 2^(2*l+1) = u (2*l+1+2) := by
  unfold weight u
  rw [show (2*l+1+2-1) = (2*l+1)+1 by omega,show (2*l+1+2)/2 = l+1 by omega,
    Nat.choose_succ_succ' (2*l+1) l,← Nat.choose_symm (show l ≤ 2*l+1 by omega),
    show 2*l+1-l=l+1 by omega,Nat.add_zero,Nat.cast_add,pow_succ _ (2*l+1)]
  field_simp
  ring

theorem weight_max (l j : ℕ) : weight l j ≤ weight l 0 := by
  unfold weight
  conv_rhs => rw [Nat.add_zero,← show 2*l+1-l = l+1 by omega,
      Nat.choose_symm (show l ≤ 2*l+1 by omega)]
  exact_mod_cast (show (2*l+1).choose (l+1+j) ≤ (2*l+1).choose l by
    simpa [show (2*l+1)/2=l by omega] using Nat.choose_le_middle (l+1+j) (2*l+1))

end SmallCaps.Switch

