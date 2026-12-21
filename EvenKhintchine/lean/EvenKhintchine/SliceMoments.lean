import EvenKhintchine.SliceMixed
import EvenKhintchine.SliceAlgebra0
import EvenKhintchine.SliceAlgebra1
import EvenKhintchine.SliceAlgebra2
import EvenKhintchine.SliceAlgebra3

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Cube
variable {n : ℕ} {f : ℝ → ℝ} {v : ℕ → ℝ}

theorem mixed0 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 0 = power0 (sums w) v := by
  simpa [mixed,power0,expect] using hv.first

theorem mixed1 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 1 = power1 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power1,sums,avg]
  | succ n ih =>
    rw [mixed1_step,sums_step,power1_step]
    rw [ih _ hv.succ,
      mixed0 _ hv.bump]

theorem mixed2 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 2 = power2 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power2,sums,avg]
  | succ n ih =>
    rw [mixed2_step,sums_step,power2_step]
    rw [ih _ hv.succ,
      mixed1 _ hv.bump,
      mixed0 _ hv.succ]

theorem mixed3 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 3 = power3 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power3,sums,avg]
  | succ n ih =>
    rw [mixed3_step,sums_step,power3_step]
    rw [ih _ hv.succ,
      mixed2 _ hv.bump,
      mixed1 _ hv.succ,
      mixed0 _ hv.bump]

theorem mixed4 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 4 = power4 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power4,sums,avg]
  | succ n ih =>
    rw [mixed4_step,sums_step,power4_step]
    rw [ih _ hv.succ,
      mixed3 _ hv.bump,
      mixed2 _ hv.succ,
      mixed1 _ hv.bump,
      mixed0 _ hv.succ]

theorem mixed5 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 5 = power5 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power5,sums,avg]
  | succ n ih =>
    rw [mixed5_step,sums_step,power5_step]
    rw [ih _ hv.succ,
      mixed4 _ hv.bump,
      mixed3 _ hv.succ,
      mixed2 _ hv.bump,
      mixed1 _ hv.succ,
      mixed0 _ hv.bump]

theorem mixed6 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 6 = power6 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power6,sums,avg]
  | succ n ih =>
    rw [mixed6_step,sums_step,power6_step]
    rw [ih _ hv.succ,
      mixed5 _ hv.bump,
      mixed4 _ hv.succ,
      mixed3 _ hv.bump,
      mixed2 _ hv.succ,
      mixed1 _ hv.bump,
      mixed0 _ hv.succ]

theorem mixed7 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 7 = power7 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power7,sums,avg]
  | succ n ih =>
    rw [mixed7_step,sums_step,power7_step]
    rw [ih _ hv.succ,
      mixed6 _ hv.bump,
      mixed5 _ hv.succ,
      mixed4 _ hv.bump,
      mixed3 _ hv.succ,
      mixed2 _ hv.bump,
      mixed1 _ hv.succ,
      mixed0 _ hv.bump]

theorem mixed8 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 8 = power8 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power8,sums,avg]
  | succ n ih =>
    rw [mixed8_step,sums_step,power8_step]
    rw [ih _ hv.succ,
      mixed7 _ hv.bump,
      mixed6 _ hv.succ,
      mixed5 _ hv.bump,
      mixed4 _ hv.succ,
      mixed3 _ hv.bump,
      mixed2 _ hv.succ,
      mixed1 _ hv.bump,
      mixed0 _ hv.succ]

theorem mixed9 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 9 = power9 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power9,sums,avg]
  | succ n ih =>
    rw [mixed9_step,sums_step,power9_step]
    rw [ih _ hv.succ,
      mixed8 _ hv.bump,
      mixed7 _ hv.succ,
      mixed6 _ hv.bump,
      mixed5 _ hv.succ,
      mixed4 _ hv.bump,
      mixed3 _ hv.succ,
      mixed2 _ hv.bump,
      mixed1 _ hv.succ,
      mixed0 _ hv.bump]

theorem mixed10 (w : Fin n → ℝ) (hv : Spectrum n f v) :
    mixed f w 10 = power10 (sums w) v := by
  induction n generalizing f with
  | zero => simp [mixed,value,power10,sums,avg]
  | succ n ih =>
    rw [mixed10_step,sums_step,power10_step]
    rw [ih _ hv.succ,
      mixed9 _ hv.bump,
      mixed8 _ hv.succ,
      mixed7 _ hv.bump,
      mixed6 _ hv.succ,
      mixed5 _ hv.bump,
      mixed4 _ hv.succ,
      mixed3 _ hv.bump,
      mixed2 _ hv.succ,
      mixed1 _ hv.bump,
      mixed0 _ hv.succ]


end EK.Slice
