import EvenKhintchine.HCost
import EvenKhintchine.Saturation

noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin l)}

theorem Rel.rank_bound {v : Fin (m+1) → H} {M : Mixture (m+1) (Fin l)}
    (h : Rel v M) (hm : 2 ≤ m) :
    rankLoss v ≤ 2*M.variance + 96*M.mean (fun j => Transition.dist (M.a j)) := by
  have hd := M.mean_mono fun j => M.mean_mono fun k =>
    coordinate_dispersion hm (M.unit j) (M.unit k)
  simp only [M.mean_add,M.mean_mul,M.mean_const,M.mean_angle] at hd
  rw [h.rank_eq,M.mean_angle,M.spread]
  linarith only [hd]

private theorem mean_square (M : Mixture n (Fin l)) (f : Fin l → ℝ) :
    M.mean f ^ 2 ≤ M.mean (fun i => f i ^ 2) := by
  have h := M.mean_nn fun i => sq_nonneg (f i - M.mean f)
  simp only [sub_sq,M.mean_add,M.mean_sub,M.mean_const,M.mean_mul,M.mean_mul'] at h
  linarith only [h]

theorem Rel.mean_cost (h : Rel v M) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    Transition.cost (lengths v) t ≤ M.mean (fun j => Transition.cost (M.a j) t) := by
  simp only [Transition.cost,lengths,abs_of_nonneg (norm_nonneg _),div_eq_mul_inv,
    M.mean_add,M.mean_mul',M.mean_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    have he := mean_square M (fun j => M.a j i^2-t i^2)
    rwa [M.mean_sub,M.mean_diag,h.diag,M.mean_const] at he
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    have hh := mean_square M (fun j => |M.a j i|)
    simp only [sq_abs,M.mean_diag,h.diag] at hh
    have hl : M.mean (fun j => |M.a j i|) ≤ ‖v i‖ := by
      nlinarith only [hh,norm_nonneg (v i),M.mean_nn (fun j => abs_nonneg (M.a j i))]
    simp only [sub_sq,sq_abs,M.mean_sub,M.mean_add,M.mean_const,M.mean_diag,h.diag,
      M.mean_mul,M.mean_mul']
    linarith only [mul_le_mul_of_nonneg_right hl (ht i)]

def penalty (v : Fin n → H) (M : Mixture n (Fin l)) (j : Fin l) :=
  rankLoss v + 20 * M.mean (fun k => angleLoss (M.a j) (M.a k))

theorem Rel.mean_penalty (h : Rel v M) :
    M.mean (penalty v M) = 21 * rankLoss v := by
  unfold penalty
  rw [M.mean_add,M.mean_const,M.mean_mul,← h.rank_eq];ring

theorem Rel.cost_bound (h : Rel v M) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (j : Fin l) :
    rankLoss v + Transition.cost (lengths v) t ≤
    2*Transition.cost (M.a j) t + penalty v M j := by
  have h1 := M.mean_mono fun k => cost_angle (M.unit j) (M.unit k) t
  rw [M.mean_add,M.mean_const,M.mean_mul] at h1
  unfold penalty
  linarith only [h1,h.mean_cost t ht]

theorem Rel.pad_bound {v : Fin (m+1) → H} {M : Mixture (m+1) (Fin l)}
    (h : Rel v M) (j : Fin l) :
    rankLoss v + padCost (lengths v) ≤ 2*padCost (M.a j) + penalty v M j := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty
    (fun i => Transition.cost (M.a j) (pad i))
  rw [padCost,padCost,hi]
  exact (add_le_add le_rfl (inf'_le _ (mem_univ i))).trans (h.cost_bound _ (pad_nonneg i) j)

def fullPenalty (v : Fin n → H) := rankLoss v + Transition.cost (lengths v) (flat n)
def padPenalty (v : Fin (n+1) → H) := rankLoss v + padCost (lengths v)
def winPenalty (q p : ℝ) (v : Fin (n+1) → H) := rankLoss v + winnerCost q p (lengths v)

theorem Rel.winner_bound {v : Fin (m+1) → H} {M : Mixture (m+1) (Fin l)}
    (h : Rel v M) (q p : ℝ) (j : Fin l) :
    winPenalty q p v ≤ 2*winnerCost q p (M.a j) + penalty v M j := by
  unfold winPenalty winnerCost
  split
  · exact h.pad_bound j
  · exact h.cost_bound _ (by intro i;unfold flat;positivity) j

end EK.Hilbert
