/- Integer potential for a reduced heavy receipt. See Potential.md. -/
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.Price

structure Potential (D b v : ℝ) (m h : ℤ) (F : ℝ → ℤ) : Prop where
  two : 2 ≤ m
  lo : 1 ≤ h
  hi : h < m
  mono : MonotoneOn F (Set.Ici 0)
  receipt : ∀ i j k : Bool,
    F ((if i then D else 0) + (if j then v else 0) + (if k then b else 0)) =
      (if i then m else 0) + (if j then h else 0) + (if k then 1 else 0)
  period : ∀ z, 0 ≤ z → F (z + D) = F z + m
  small : ∀ z, 0 ≤ z → F (z + b) ≤ F z + 1
  exact_step : ∀ z, 0 ≤ z → z ≤ v → F (z + b) = F z + 1

namespace Offset

variable {D b v : ℝ}

noncomputable def count (D b x : ℝ) : ℤ :=
  ⌊x / D⌋ * ⌊D / b⌋ + ⌊(x - (⌊x / D⌋ : ℝ) * D) / b⌋

private theorem rem_bounds (hd : 0 < D) (x : ℝ) :
    0 ≤ x - (⌊x / D⌋ : ℝ) * D ∧ x - (⌊x / D⌋ : ℝ) * D < D := by
  have hup := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x / D))
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le _)), by linarith⟩

private theorem period (hd : 0 < D) (x : ℝ) :
    count D b (x + D) = count D b x + ⌊D / b⌋ := by
  have h : ⌊(x + D) / D⌋ = ⌊x / D⌋ + 1 := by
    rw [add_div, div_self hd.ne', Int.floor_add_one]
  unfold count
  rw [h, Int.cast_add, Int.cast_one,
    show x + D - ((⌊x / D⌋ : ℝ) + 1) * D = x - (⌊x / D⌋ : ℝ) * D by ring,
    add_mul, one_mul, add_right_comm]

private theorem first (hd : 0 < D) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ D) :
    count D b t = ⌊t / b⌋ := by
  rcases hu.eq_or_lt with rfl | h
  · simp [count, div_self hd.ne']
  have hq : ⌊t / D⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ht hd.le, (div_lt_one hd).mpr h⟩
  simp [count, hq]

private theorem mono (hd : 0 < D) (hb : 0 < b) : Monotone (count D b) := by
  intro x y hxy
  have hq := Int.floor_mono (div_le_div_of_nonneg_right hxy hd.le)
  unfold count
  rcases hq.eq_or_lt with h | h
  · rw [h]
    exact add_le_add le_rfl (Int.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub hxy le_rfl) hb.le))
  have hl := Int.floor_nonneg.mpr (div_nonneg (rem_bounds hd y).1 hb.le)
  have hu := Int.floor_mono (div_le_div_of_nonneg_right (rem_bounds hd x).2.le hb.le)
  have hmul := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr h)
    (Int.floor_nonneg.mpr (div_nonneg hd.le hb.le))
  rw [add_mul, one_mul] at hmul
  omega

private theorem step (hb : 0 < b) (t : ℝ) :
    ⌊(t + b) / b⌋ = ⌊t / b⌋ + 1 := by
  rw [add_div, div_self hb.ne', Int.floor_add_one]

private theorem small (hd : 0 < D) (hb : 0 < b) (hbd : b ≤ D) (x : ℝ) :
    count D b (x + b) ≤ count D b x + 1 := by
  let k := ⌊x / D⌋
  let t := x - (k : ℝ) * D
  obtain ⟨hl, hu⟩ : 0 ≤ t ∧ t < D := rem_bounds hd x
  by_cases h : t + b < D
  · have hk : ⌊(x + b) / D⌋ = k := by
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ hd).mpr
        dsimp [t] at hl
        linarith
      · apply (div_lt_iff₀ hd).mpr
        dsimp [t] at h
        linarith
    unfold count
    rw [hk, show x + b - (k : ℝ) * D = t + b by unfold t; ring, step hb]
    change k * ⌊D / b⌋ + (⌊t / b⌋ + 1) ≤ k * ⌊D / b⌋ + ⌊t / b⌋ + 1
    exact (add_assoc _ _ _).symm.le
  · have hk : ⌊(x + b) / D⌋ = k + 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ hd).mpr
        dsimp [t] at h
        linarith
      · apply (div_lt_iff₀ hd).mpr
        dsimp [t] at hu
        linarith
    have hr : ⌊(x + b - ((k : ℝ) + 1) * D) / b⌋ = 0 := by
      apply Int.floor_eq_zero_iff.mpr
      dsimp [t] at hu h
      exact ⟨div_nonneg (by linarith) hb.le, (div_lt_one hb).mpr (by linarith)⟩
    have hm := Int.floor_mono (div_le_div_of_nonneg_right (le_of_not_gt h) hb.le)
    rw [step hb] at hm
    unfold count
    rw [hk, Int.cast_add, Int.cast_one, hr, add_zero, add_mul, one_mul]
    change k * ⌊D / b⌋ + ⌊D / b⌋ ≤ k * ⌊D / b⌋ + ⌊t / b⌋ + 1
    rw [add_assoc]
    exact add_le_add le_rfl hm

end Offset

open Offset

theorem potential {D b v : ℝ} (hb : 0 < b) (hv : 0 < v) (hd : 2*b ≤ D)
    (hs : v+b ≤ D) : ∃ m h F, Potential D b v m h F := by
  have hD : 0 < D := by linarith
  let ρ := max 0 (b-v)
  have hl : 0 ≤ ρ := le_max_left _ _
  have hu : ρ < b := max_lt hb (by linarith)
  have hvb : b ≤ v + ρ := by linarith [show b-v ≤ ρ from le_max_right _ _]
  have hvs : v + ρ + b ≤ D := by
    have hρ : ρ ≤ D-v-b := max_le (by linarith) (by linarith)
    linarith
  let m := ⌊D / b⌋
  let F := fun z => count D b (z + ρ)
  have hz : F 0 = 0 := by
    unfold F
    rw [zero_add, first hD hl (by linarith)]
    exact Int.floor_eq_zero_iff.mpr ⟨div_nonneg hl hb.le, (div_lt_one hb).mpr hu⟩
  have per (z : ℝ) : F (z + D) = F z + m := by
    unfold F
    rw [add_right_comm z, period hD]
  have inc (z : ℝ) (h : 0 ≤ z) (hh : z ≤ v) : F (z + b) = F z + 1 := by
    unfold F
    rw [add_right_comm z, first hD (by linarith) (by linarith),
      first hD (by linarith) (by linarith), step hb]
  refine ⟨m, F v, F, ?_, ?_, ?_, ?_, ?_, fun z _ => per z, ?_, inc⟩
  · exact Int.le_floor.mpr ((le_div_iff₀ hb).mpr (by push_cast; exact hd))
  · unfold F
    rw [first hD (by linarith) (by linarith)]
    exact Int.le_floor.mpr ((le_div_iff₀ hb).mpr (by push_cast; linarith))
  · have h := Int.floor_mono (div_le_div_of_nonneg_right hvs hb.le)
    rw [step hb] at h
    unfold F
    rw [first hD (by linarith) (by linarith)]
    exact Int.add_one_le_iff.mp h
  · intro x _ y _ h
    exact mono hD hb (add_le_add h le_rfl)
  · intro i j k
    have h₁ : F b = 1 := by simpa [hz] using inc 0 le_rfl hv.le
    have h₂ := inc v hv.le le_rfl
    have h₃ (z : ℝ) : F (D + z) = m + F z := by rw [add_comm D, per, add_comm]
    have h₄ : F D = m := by simpa [hz] using per 0
    cases i <;> cases j <;> cases k <;>
      simp [add_assoc, hz, h₁, h₂, h₃, h₄]
  · intro z _
    unfold F
    rw [add_right_comm z]
    exact small hD hb (by linarith) _

end Msverify.K3.Price
