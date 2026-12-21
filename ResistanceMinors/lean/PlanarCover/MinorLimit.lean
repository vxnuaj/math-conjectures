module
public import PlanarCover.ReserveLimit
/-! The supremum and lower limit in the minor theorem, with the
same indexing convention as the statement. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage
open Filter Topology Real
def minorRatios (k : ℕ) : Set ℝ := {v | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
  (H : W → Finset W), SimpleConnected H ∧ Excludes H (k+1) ∧
    ∃ x y, x ≠ y ∧ v = (distance H x y:ℝ)/resistance H x y}

theorem ratio_supremum {k : ℕ} (hk : 0 < k) :
    (minorRatios k).Nonempty ∧ sSup (minorRatios k) = optimum k := by
  have h : IsLUB (minorRatios k) (optimum k) := by
    rw [isLUB_iff_le_iff]
    intro b
    rw [← valid_iff hk]
    constructor
    · rintro t _ ⟨W,_,_,G,sc,ex,x,y,i,rfl⟩
      exact (div_le_iff₀ (inv_pos.mpr (capacity_pos sc i))).mpr (t G sc ex x y i)
    intro f W _ _ G sc ex x y i
    exact (div_le_iff₀ (inv_pos.mpr (capacity_pos sc i))).mp
      (f ⟨W,_,_,G,sc,ex,x,y,i,rfl⟩)
  have m : (minorRatios k).Nonempty := by
    by_contra v
    have : optimum k ≤ 0 := (isLUB_iff_le_iff.mp h 0).mpr fun _ m => False.elim (v ⟨_,m⟩)
    linarith only [this,lower_optimum hk]
  exact ⟨m,h.csSup_eq m⟩

lemma end_value : endCoefficient = (2:ℝ)^(2/3:ℝ)/12 := by
  rw [endCoefficient,div_eq_div_iff (by positivity) (by norm_num)]
  rw [← mul_assoc,mul_right_comm _ (3:ℝ),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem minor_liminf :
    (2:ℝ)^(2/3:ℝ)/12 ≤ liminf (fun k : ℕ => optimum k/(k:ℝ)^(4/3:ℝ)) atTop := by
  rw [← end_value]
  have b : ∀ᶠ k : ℕ in atTop, optimum k/(k:ℝ)^(4/3:ℝ) ≤ 5904 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have p : (0:ℝ) < k := by exact_mod_cast hk
    exact (div_le_iff₀ (by positivity)).mpr (power_bounds hk).2
  have m : ∀ᶠ k : ℕ in atTop, 0 ≤ optimum k/(k:ℝ)^(4/3:ℝ) :=
    (end_asymptotic Strip.end_range.1).mono fun _ i => i.le
  exact (le_liminf_iff (isBoundedUnder_of_eventually_le b).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge m)).mpr fun _ h => end_asymptotic h

end Cover.Voltage
end
