import EvenKhintchine.SliceSpectrum

noncomputable section
namespace EK.Slice

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

open Lattice Cube Finset

def sums {n : ℕ} (w : Fin n → ℝ) (i : ℕ) := ∑ j, w j^i
def mixed {n : ℕ} (f : ℝ → ℝ) (w : Fin n → ℝ) (j : ℕ) :=
  avg (fun s => f (walk s) * value w s^j)

theorem sums_step {n : ℕ} (w : Fin (n+1) → ℝ) :
    sums w = fun i => w 0^i+sums (drop w) i := by
  funext i
  simp [sums,drop,Fin.sum_univ_succ]

variable {n : ℕ}
 
theorem mixed1_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 1 =
      1*(w 0)^0*mixed (smooth f) (drop w) 1 +
      1*(w 0)^1*mixed (delta f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed2_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 2 =
      1*(w 0)^0*mixed (smooth f) (drop w) 2 +
      2*(w 0)^1*mixed (delta f) (drop w) 1 +
      1*(w 0)^2*mixed (smooth f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed3_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 3 =
      1*(w 0)^0*mixed (smooth f) (drop w) 3 +
      3*(w 0)^1*mixed (delta f) (drop w) 2 +
      3*(w 0)^2*mixed (smooth f) (drop w) 1 +
      1*(w 0)^3*mixed (delta f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed4_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 4 =
      1*(w 0)^0*mixed (smooth f) (drop w) 4 +
      4*(w 0)^1*mixed (delta f) (drop w) 3 +
      6*(w 0)^2*mixed (smooth f) (drop w) 2 +
      4*(w 0)^3*mixed (delta f) (drop w) 1 +
      1*(w 0)^4*mixed (smooth f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed5_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 5 =
      1*(w 0)^0*mixed (smooth f) (drop w) 5 +
      5*(w 0)^1*mixed (delta f) (drop w) 4 +
      10*(w 0)^2*mixed (smooth f) (drop w) 3 +
      10*(w 0)^3*mixed (delta f) (drop w) 2 +
      5*(w 0)^4*mixed (smooth f) (drop w) 1 +
      1*(w 0)^5*mixed (delta f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed6_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 6 =
      1*(w 0)^0*mixed (smooth f) (drop w) 6 +
      6*(w 0)^1*mixed (delta f) (drop w) 5 +
      15*(w 0)^2*mixed (smooth f) (drop w) 4 +
      20*(w 0)^3*mixed (delta f) (drop w) 3 +
      15*(w 0)^4*mixed (smooth f) (drop w) 2 +
      6*(w 0)^5*mixed (delta f) (drop w) 1 +
      1*(w 0)^6*mixed (smooth f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed7_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 7 =
      1*(w 0)^0*mixed (smooth f) (drop w) 7 +
      7*(w 0)^1*mixed (delta f) (drop w) 6 +
      21*(w 0)^2*mixed (smooth f) (drop w) 5 +
      35*(w 0)^3*mixed (delta f) (drop w) 4 +
      35*(w 0)^4*mixed (smooth f) (drop w) 3 +
      21*(w 0)^5*mixed (delta f) (drop w) 2 +
      7*(w 0)^6*mixed (smooth f) (drop w) 1 +
      1*(w 0)^7*mixed (delta f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed8_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 8 =
      1*(w 0)^0*mixed (smooth f) (drop w) 8 +
      8*(w 0)^1*mixed (delta f) (drop w) 7 +
      28*(w 0)^2*mixed (smooth f) (drop w) 6 +
      56*(w 0)^3*mixed (delta f) (drop w) 5 +
      70*(w 0)^4*mixed (smooth f) (drop w) 4 +
      56*(w 0)^5*mixed (delta f) (drop w) 3 +
      28*(w 0)^6*mixed (smooth f) (drop w) 2 +
      8*(w 0)^7*mixed (delta f) (drop w) 1 +
      1*(w 0)^8*mixed (smooth f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed9_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 9 =
      1*(w 0)^0*mixed (smooth f) (drop w) 9 +
      9*(w 0)^1*mixed (delta f) (drop w) 8 +
      36*(w 0)^2*mixed (smooth f) (drop w) 7 +
      84*(w 0)^3*mixed (delta f) (drop w) 6 +
      126*(w 0)^4*mixed (smooth f) (drop w) 5 +
      126*(w 0)^5*mixed (delta f) (drop w) 4 +
      84*(w 0)^6*mixed (smooth f) (drop w) 3 +
      36*(w 0)^7*mixed (delta f) (drop w) 2 +
      9*(w 0)^8*mixed (smooth f) (drop w) 1 +
      1*(w 0)^9*mixed (delta f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring

theorem mixed10_step (w : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    mixed f w 10 =
      1*(w 0)^0*mixed (smooth f) (drop w) 10 +
      10*(w 0)^1*mixed (delta f) (drop w) 9 +
      45*(w 0)^2*mixed (smooth f) (drop w) 8 +
      120*(w 0)^3*mixed (delta f) (drop w) 7 +
      210*(w 0)^4*mixed (smooth f) (drop w) 6 +
      252*(w 0)^5*mixed (delta f) (drop w) 5 +
      210*(w 0)^6*mixed (smooth f) (drop w) 4 +
      120*(w 0)^7*mixed (delta f) (drop w) 3 +
      45*(w 0)^8*mixed (smooth f) (drop w) 2 +
      10*(w 0)^9*mixed (delta f) (drop w) 1 +
      1*(w 0)^10*mixed (smooth f) (drop w) 0 := by
  unfold mixed
  rw [avg_step (n:=n)]
  simp only [← avg_mul,← avg_add]
  apply avg_congr
  intro s
  simp only [value_cons,walk_step,smooth,delta,sign,if_true,Bool.false_eq_true,ite_false]
  ring


end EK.Slice
