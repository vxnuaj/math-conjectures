import EvenKhintchine.SliceProducts

noncomputable section
namespace EK.Slice
open Finset Real

structure Region (L B C D : ℝ) : Prop where
  c0 : 0 ≤ 2*L-B-L^2
  c1 : 0 ≤ L^2
  c2 : 0 ≤ D
  c3 : 0 ≤ 12*L-7*B
  c4 : 0 ≤ B+2*C+D
  c5 : 0 ≤ B-2*C+D
  c6 : 0 ≤ B-D
  c7 : 0 ≤ 8*L-7*B+4*C-D

theorem Region.nn {L B C D : ℝ} (h : Region L B C D) : 0 ≤ L ∧ 0 ≤ B := by
  constructor <;> linarith only [h.c0,h.c1,h.c2,h.c6]

variable {n : ℕ} {w : Fin n → ℝ}

theorem Normal.pair (hw : Normal w) (i j : Fin n) (h : i ≠ j) : w i^2+w j^2 ≤ 1 := by
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset (Fin n)))
    (f:=fun t => w t^2) (fun _ _ _ => sq_nonneg _)
  have ht : ∑ t, w t^2 = 1 := hw.2
  simpa [h,ht] using hh

theorem Normal.covariance (hw : Normal w) :
    0 ≤ (n:ℝ)*(sums w 4-sums w 6)-(1-sums w 4) := by
  have h : 0 ≤ z2 (fun i j =>
      1*(w i^4*w j^0)+1*(w i^0*w j^4)+(-2)*(w i^2*w j^2)+
      (-1)*(w i^6*w j^0)+(-1)*(w i^0*w j^6)+1*(w i^4*w j^2)+1*(w i^2*w j^4)) := by
    apply z2_nn
    intro i j hij
    convert! mul_nonneg (sq_nonneg (w i^2-w j^2)) (sub_nonneg.mpr (hw.pair i j hij)) using 1
    ring
  have hz : sums w 0=n := by simp [sums]
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hz,hw.2] at h
  linarith only [h]

theorem Normal.pair_mean (hw : Normal w) :
    7*(sums w 3-sums w 5) ≤ 5*(1-sums w 4) := by
  have h : 0 ≤ z2 (fun i j =>
      10*(w i^2*w j^2)+(-7)*(w i^3*w j^2)+(-7)*(w i^2*w j^3)) := by
    apply z2_nn
    intro i j hij
    have h0 : 0 ≤ 10-7*(w i+w j) := by
      nlinarith only [hw.pair i j hij,sq_nonneg (w i-w j),sq_nonneg (w i+w j-10/7)]
    convert! mul_nonneg (mul_nonneg (sq_nonneg (w i)) (sq_nonneg (w j))) h0 using 1
    ring
  simp only [z2_add,z2_mul,z2_mon,d2,d1,Nat.reduceAdd,hw.2] at h
  linarith only [h]

theorem Normal.region (hw : Normal w) :
    Region (1-sums w 3) (1-sums w 4) (sums w 3-sums w 5) (sums w 4-sums w 6) := by
  have hl (i : Fin n) : 0 ≤ 1-w i := sub_nonneg.mpr (hw.radius i).2
  have h0 (i : Fin n) : 0 ≤ 1-w i^2 := by nlinarith [(hw.radius i).1,(hw.radius i).2]
  have h (a b c d e : ℝ) (hh : ∀ i, 0 ≤ w i^2*(a+b*w i+c*w i^2+d*w i^3+e*w i^4)) :
      0 ≤ a+b*sums w 3+c*sums w 4+d*sums w 5+e*sums w 6 := by
    have h1 : 0 ≤ z1 (fun i => a*w i^2+b*w i^3+c*w i^4+d*w i^5+e*w i^6) := by
      apply z1_nn
      intro i
      convert! hh i using 1
      ring
    simpa only [z1_add,z1_mul,z1_mon,d1,hw.2,mul_one] using h1
  constructor
  · have hs := sum_mul_sq_le_sq_mul_sq univ w (fun i => w i^2)
    have hf : (sums w 3)^2 ≤ sums w 2*sums w 4 := by
      simpa only [sums,← pow_succ',← pow_mul,show 2*2=(4:ℕ) by rfl] using hs
    rw [hw.2] at hf
    linarith only [hf]
  · exact sq_nonneg _
  · have ht := h 0 0 1 0 (-1) fun i => by
      convert! mul_nonneg (sq_nonneg (w i^2)) (h0 i) using 1
      ring
    linarith only [ht]
  · have ht := h 25 (-95) 119 (-49) 0 fun i => by
      convert! mul_nonneg (mul_nonneg (sq_nonneg (w i)) (hl i)) (sq_nonneg (7*w i-5)) using 1
      ring
    linarith only [ht,hw.pair_mean]
  · have ht := h 1 2 0 (-2) (-1) fun i => by
      convert! mul_nonneg (mul_nonneg (sq_nonneg (w i)) (h0 i)) (sq_nonneg (1+w i)) using 1
      ring
    linarith only [ht]
  · have ht := h 1 (-2) 0 2 (-1) fun i => by
      convert! mul_nonneg (mul_nonneg (sq_nonneg (w i)) (h0 i)) (sq_nonneg (1-w i)) using 1
      ring
    linarith only [ht]
  · have ht := h 1 0 (-2) 0 1 fun i => by
      convert! mul_nonneg (sq_nonneg (w i)) (sq_nonneg (1-w i^2)) using 1
      ring
    linarith only [ht]
  · have ht := h 1 (-4) 6 (-4) 1 fun i => by
      convert! mul_nonneg (sq_nonneg (w i)) (sq_nonneg ((1-w i)^2)) using 1
      ring
    linarith only [ht]

end EK.Slice
