import EvenKhintchine.SliceOuterCert
import EvenKhintchine.SliceFar
import EvenKhintchine.SliceObserve
import EvenKhintchine.SliceWalk

noncomputable section
namespace EK.Slice
open Real Cube Lattice Set

variable {n : ℕ} {w : Fin n → ℝ} {q k N : ℝ}

theorem end_cert {u : ℕ → ℝ}
    (h : Region (1-u 3) (1-u 4) (u 3-u 5) (u 4-u 6))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hn : 7 ≤ N) (hk : k=3 ∨ 5 ≤ k) (hb : k ≤ N-2) :
    0 ≤ outerDiff N k q u := by
  rcases hk with rfl|hk
  · have ht := three_cert h hq hu (by linarith : 0 ≤ N-7)
    rwa [show 7+(N-7)=N by ring] at ht
  have ht := tail_cert h hq hu (by linarith : 0 ≤ N-k-2) (by linarith : 0 ≤ k-5)
  rwa [show 7+(N-k-2)+(k-5)=N by ring,show 5+(k-5)=k by ring] at ht

theorem outer_start {L B C D : ℝ} (h : Region L B C D) (hq : 0 ≤ q) (hu : q ≤ 1)
    (hn : 7 ≤ N) (hk : 3 ≤ k) :
    (1-q)*k^2*(k^2-1)*(3*B-4*L) ≤ 3/4*k^4*L*(N-3) := by
  have hb : 3*B-4*L ≤ 2*L := by linarith only [h.c0,h.c1]
  have h1 : 0 ≤ k^2-1 := by nlinarith
  have h2 := h.nn.1
  have h3 := sub_nonneg.mpr hu
  have h4 : (1-q)*k^2*(k^2-1) ≤ k^4 := by
    linarith only [mul_nonneg (mul_nonneg hq (sq_nonneg k)) h1,sq_nonneg k]
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1-q)*k^2*(k^2-1)),
    mul_le_mul_of_nonneg_right h4 h2,
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ k^4*L),show 0 ≤ k^4*L by positivity]

theorem start_cert {u : ℕ → ℝ}
    (h : Region (1-u 3) (1-u 4) (u 3-u 5) (u 4-u 6))
    (hH : 0 ≤ initial N (1-u 3) (1-u 4))
    (hq : 0 ≤ q) (hu : q ≤ 1) (hn : 7 ≤ N) (hk : 3 ≤ k) :
    -(1-q)*k^2*outer0 N k u ≤
      outDen N*ceiling q k (1-u 3) (initial N (1-u 3) (1-u 4)) := by
  have ha := mul_le_mul_of_nonneg_right (outer_start h hq hu hn hk)
    (mul_nonneg (by linarith : 0 ≤ N-4) (by linarith : 0 ≤ N-5))
  have hf : 0 ≤ farCoeff q := by unfold farCoeff;linarith
  have he : 0 ≤ outDen N := mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hh := mul_nonneg (mul_nonneg he hf) hH
  unfold ceiling outer0 initial outDen at *
  linarith only [ha,hh]

theorem outer_mark {u : ℝ} (hk : 0 < k) (w : Fin n → ℝ) (q : ℝ) :
    k^2*mark w k (fun y => far q (u/k*y)) =
      expense q k (weighted w k 0) (u*weighted w k 1) (u^2*weighted w k 2) := by
  unfold expense
  simp only [mark,observe,weighted_eq,div_eq_mul_inv,mul_assoc]
  simp only [← avg_mul,← avg_mul',← avg_add,← avg_sub]
  apply avg_congr
  intro z
  unfold far tangent
  field_simp
  ring

theorem outer_charge (hn : 7 ≤ n) (ho : Odd n) (hw : Normal w)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hk : k=3 ∨ 5 ≤ k) {u : ℝ} (hs : u ∈ Icc (0:ℝ) 1) :
    k^2*mark w k (fun y => far q (u/k*y)) ≤
      2*intensity n k*ceiling q k (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4)) := by
  have hN : (7:ℝ) ≤ n := by exact_mod_cast hn
  have h6 : 6 ≤ n := by omega
  have h3 : 3 ≤ k := by rcases hk with rfl|h <;> linarith
  have h0 := intensity_nn (by omega : 3 ≤ n) k
  have hd : 0 < outDen n := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let Y := 2*intensity n k*ceiling q k (1-sums w 3) (initial n (1-sums w 3) (1-sums w 4))
  have h1 : expense q k (weighted w k 0) (weighted w k 1) (weighted w k 2) ≤ Y := by
    have he : 0 ≤ 2*intensity n k*outerDiff n k q (sums w) := by
      rcases le_or_gt k ((n:ℝ)-2) with h|h
      · exact mul_nonneg (by positivity) (end_cert hw.region hq hu hN hk h)
      rw [intensity_vanish (by omega) h];simp
    apply le_of_mul_le_mul_left _ hd
    unfold Y
    unfold outerDiff outDen expense at *
    linear_combination he + (-(1-q)*k^2)*outer0_law h6 hw k +
      (-(1-q)*(2-q)*k/5)*outer1_law h6 hw k + farCoeff q*outer2_law h6 hw k
  have h2 : -(1-q)*k^2*weighted w k 0 ≤ Y := by
    have he := mul_le_mul_of_nonneg_left (start_cert hw.region (initial_nn hn ho hw) hq hu hN h3)
      (by positivity : 0 ≤ 2*intensity n k)
    apply le_of_mul_le_mul_left _ hd
    unfold Y outDen
    unfold outDen at he
    linear_combination he + (-(1-q)*k^2)*outer0_law h6 hw k
  have h4 : u^2 ≤ u := by nlinarith [hs.1,hs.2]
  have hf : 0 ≤ farCoeff q := by unfold farCoeff;linarith
  have hh := mul_le_mul_of_nonneg_left h4 (mul_nonneg hf (weighted_nn w k 1))
  rw [outer_mark (by linarith)]
  change expense _ _ _ _ _ ≤ Y
  unfold expense at h1 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 hs.1,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2),hh]

end EK.Slice
