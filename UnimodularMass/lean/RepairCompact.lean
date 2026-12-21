import RepairPatch
noncomputable section
open Finset Real
namespace Mass.Repair
variable {J I : Type} [Fintype J] [Fintype I]
variable {Ω : Type} {B : Finset Ω} {p : Ω → ℝ} {t : I → ℝ} {A Z : Ω → Board J I}
  {x y : Ω} {U V : Board J I}

def feasible (B : Finset Ω) (p : Ω → ℝ) (A : Ω → Board J I) (t : I → ℝ) :
    Set (Ω → Board J I) :=
  Set.Icc 0 1 ∩
  ((⋂ x ∈ B, ⋂ j, {Z | col (Z x) j = col (A x) j}) ∩
  ({Z | mean B p Z = mean B p A} ∩
   {Z | cost B p A Z + scale I * error B p t Z ≤ scale I * error B p t A}))

theorem continuousError (B : Finset Ω) (p : Ω → ℝ) (t : I → ℝ) :
    Continuous (error (J := J) B p t) := by unfold error loss row; fun_prop

theorem compact (B : Finset Ω) (p : Ω → ℝ) (A : Ω → Board J I) (t : I → ℝ) :
    IsCompact (feasible B p A t) := by
  unfold feasible
  refine isCompact_Icc.inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_eq (by unfold col; fun_prop) continuous_const
  · exact isClosed_eq (by unfold mean; fun_prop) continuous_const
  · exact isClosed_le ((show Continuous (cost B p A) by unfold cost length; fun_prop).add
      (continuous_const.mul (continuousError _ _ _))) continuous_const

theorem start (B : Finset Ω) (p : Ω → ℝ) (t : I → ℝ) (h : A ∈ Set.Icc 0 1) :
    A ∈ feasible B p A t := by
  refine ⟨h,by simp, rfl,?_⟩
  simp [cost,length]

omit [Fintype I] in
theorem opposite (pos : ∀ x ∈ B, 0 < p x) (norm : ∑ x ∈ B, p x = 1)
    (e : mean B p Z = mean B p A) {i : I} (m : row (Z x) i ≠ goal B p A i) (hx : x ∈ B) :
    (∃ y ∈ B, goal B p A i < row (Z y) i) ∧ (∃ y ∈ B, row (Z y) i < goal B p A i) := by
  have eq : ∑ y ∈ B, p y * row (Z y) i = ∑ y ∈ B, p y * goal B p A i := by
    rw [← sum_mul,norm,one_mul,← goal,goalEq,e,goalEq]
  constructor
  · by_contra! lt
    exact (sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (lt y hy) (pos y hy).le)
      ⟨x,hx,mul_lt_mul_of_pos_left ((lt x hx).lt_of_ne m) (pos x hx)⟩).ne eq
  by_contra! lt
  exact (sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_left (lt y hy) (pos y hy).le)
    ⟨x,hx,mul_lt_mul_of_pos_left ((lt x hx).lt_of_ne m.symm) (pos x hx)⟩).ne eq.symm
end Mass.Repair
