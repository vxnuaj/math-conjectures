import EvenKhintchine.TieAngle
import EvenKhintchine.HMean

noncomputable section
namespace EK.Tie
open Real Finset Cube Hilbert
variable {n l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin n → H} {M : Mixture n (Fin l)}

theorem rank (h : Rel v M) {t : Fin l → Fin n → ℝ} (ht : ∀ i,target (t i)) :
    rankLoss v ≤ 2*M.variance + 224*M.mean (fun j => distance (M.a j) (t j)) := by
  have hd := M.mean_mono fun j => M.mean_mono fun k =>
    dispersion (M.unit j) (M.unit k) (ht j) (ht k)
  simp only [M.mean_add,M.mean_mul,M.mean_const,M.mean_angle] at hd
  rw [h.rank_eq,M.mean_angle,M.spread]
  linarith only [hd]

theorem mean_distance (h : Rel v M) {t : Fin n → ℝ} (ht : target t) :
    distance (lengths v) t ≤ M.mean (fun k => distance (M.a k) t) := by
  simp only [distance,lengths,abs_of_nonneg (norm_nonneg _),M.mean_sum]
  apply sum_le_sum
  intro i _
  have hh := M.mean_nn fun k => sq_nonneg (|M.a k i|-‖v i‖)
  simp only [sub_sq,sq_abs,M.mean_sub,M.mean_add,M.mean_const,M.mean_diag,h.diag,
    M.mean_mul,M.mean_mul'] at hh
  have hl : M.mean (fun j => |M.a j i|) ≤ ‖v i‖ := by
    by_cases hn : ‖v i‖=0
    · have hs := M.mean_nn fun k => sq_nonneg (|M.a k i|-M.mean (fun j => |M.a j i|))
      simp only [sub_sq,sq_abs,M.mean_sub,M.mean_add,M.mean_const,M.mean_diag,h.diag,
        M.mean_mul,M.mean_mul',hn] at hs
      rw [hn]
      nlinarith
    exact le_of_mul_le_mul_right (by linarith only [hh]) ((norm_nonneg _).lt_of_ne (Ne.symm hn))
  simp only [sub_sq,sq_abs,M.mean_sub,M.mean_add,M.mean_const,M.mean_diag,h.diag,
    M.mean_mul,M.mean_mul']
  linarith only [mul_le_mul_of_nonneg_right hl (ht.2.1 i)]

theorem near_mean (h : Rel v M) {t : Fin l → Fin n → ℝ} (ht : ∀ i,target (t i)) :
    ∃ b, target b ∧ rankLoss v + distance (lengths v) b ≤
      10*M.variance + 1122*M.mean (fun j => distance (M.a j) (t j)) := by
  have hn : Nonempty (Fin l) := by
    by_contra! he
    have h0 := M.total
    simp [Finset.univ_eq_empty] at h0
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => distance (lengths v) (t i)) univ_nonempty
  have hh (j k : Fin l) : distance (M.a k) (t j) ≤
      2*distance (M.a j) (t j)+4*angleLoss (M.a j) (M.a k) := by
    have h1 := sum_le_sum (s:=univ) fun u _ =>
      show (|M.a k u|-t j u)^2 ≤
        2*(|M.a j u|-t j u)^2+2*(|M.a j u| - |M.a k u|)^2 by
          linarith only [sq_nonneg (2* |M.a j u|-|M.a k u|-t j u)]
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h1
    unfold distance
    linarith only [h1,lengths_cost (M.unit j) (M.unit k)]
  have h1 := M.mean_mono fun j => ((hi j (mem_univ _)).trans
    (mean_distance h (ht j))).trans (M.mean_mono (hh j))
  simp only [M.mean_add,M.mean_const,M.mean_mul,← h.rank_eq] at h1
  exact ⟨_,ht i,by linarith only [h1,rank h ht]⟩

end EK.Tie
