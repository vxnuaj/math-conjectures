import EvenKhintchine.HMean

noncomputable section
namespace EK.Hilbert
open Real Finset Cube Transition
variable {m l : ℕ} {p q c d u A : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {v : Fin (m+1) → H} {M : Mixture (m+1) (Fin l)}

def reduced (c : ℝ) := min (1/840) (c/2018)

theorem reduced_pos (hc : 0 < c) : 0 < reduced c := by unfold reduced;positivity

private theorem charge {x : ℝ} {f : Fin l → ℝ}
    (h : Rel v M) (hm : 2 ≤ m) (hu : 0 ≤ u) (hd : 0 ≤ d) (hu' : d ≤ 1/840)
    (hh : x + u*(M.variance/20) ≤ M.mean f)
    (hf : ∀ j, f j + u*(2016*d*Transition.dist (M.a j)) ≤ A + u*(d*penalty v M j)) :
    x ≤ A := by
  have h1 := M.mean_mono hf
  simp only [M.mean_add,M.mean_mul,M.mean_const,h.mean_penalty] at h1
  have h2 : d * (21*rankLoss v) ≤ M.variance/20 + 2016*d*M.mean (fun j => Transition.dist (M.a j)) :=
    by linarith only [mul_le_mul_of_nonneg_left (h.rank_bound hm) hd,
      mul_le_mul_of_nonneg_right hu' M.var_nn]
  linarith only [h1,hh,mul_le_mul_of_nonneg_left h2 hu]

private theorem compare_cost {r s t z x y : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hc : d ≤ c/2018) (hs : 0 ≤ s) (hz : z ≤ s) (ht : t ≤ 2*s+r)
    (hx : x ≤ y-u*(c*s)) :
    x+u*(2016*d*z) ≤ y-u*(d*t)+u*(d*r) := by
  have h : 2016*d*z + d*t ≤ c*s + d*r := by
    linarith only [mul_le_mul_of_nonneg_left hz hd,mul_le_mul_of_nonneg_left ht hd,
      mul_le_mul_of_nonneg_right hc hs]
  linarith only [hx,mul_le_mul_of_nonneg_left h hu]

theorem split_lift (hm : 2 ≤ m) (hp : 2 < p) (hu : p ≤ 4)
    (hc : 0 < c) (hs : SplitGap m c p) (hv : unit v) :
    momentH v p ≤ max (moment (flat (m+1)) p - (p-2)*(reduced c * fullPenalty v))
      (moment (flat m) p - (p-2)*(reduced c * padPenalty v)) := by
  obtain ⟨l,M,h⟩ := represent (by omega) v hv
  have hd := (reduced_pos hc).le
  have hh : reduced c ≤ c/2018 := min_le_right _ _
  have ht := sub_nonneg.mpr hp.le
  refine charge h hm ht hd (min_le_left _ _) (f:=fun j => moment (M.a j) p)
    (h.basic hp hu) (fun j => ?_)
  rw [← max_add_add_right]
  rcases le_max_iff.mp (hs (M.a j) (M.unit j)) with hl|hl
  · exact le_max_of_le_left (compare_cost ht hd hh (cost_nonneg _ _)
      (min_le_left _ _) (h.cost_bound _ (fun _ => by unfold flat;positivity) j) hl)
  · exact le_max_of_le_right (compare_cost ht hd hh (padCost_nn _)
      (min_le_right _ _) (h.pad_bound j) hl)

private theorem one_branch {f : Fin l → ℝ} {x t : ℝ} {s : Fin l → ℝ}
    (h : Rel v M) (hm : 2 ≤ m) (hu : 0 ≤ u) (hd : 0 ≤ d) (hu' : d ≤ 1/840) (hc : d ≤ c/2018)
    (hh : x + u*(M.variance/20) ≤ M.mean f)
    (hf : ∀ j, f j + u*(c*s j) ≤ A)
    (hs : ∀ j, Transition.dist (M.a j) ≤ s j)
    (ht : ∀ j, t ≤ 2*s j+penalty v M j) :
    x + u*(d*t) ≤ A := by
  rw [← le_sub_iff_add_le]
  exact charge h hm hu hd hu' hh (fun j => compare_cost hu hd hc
    ((Transition.dist_nonneg _).trans (hs j)) (hs j) (ht j)
    (le_sub_iff_add_le.mpr (hf j)))

theorem winner_lift (hm : 2 ≤ m) (hp : 2 < p) (hu : p ≤ 4)
    (hc : 0 < c) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hs : WinnerBound m q p (c*z)) (hv : unit v) :
    momentH v p + (p-2)*(reduced c*z*winPenalty q p v) ≤ Best m p := by
  obtain ⟨l,M,h⟩ := represent (by omega) v hv
  have hd := (reduced_pos hc).le
  have h1 : reduced c ≤ c/2018 := min_le_right _ _
  have h2 : reduced c ≤ 1/840 := min_le_left _ _
  refine one_branch h hm (sub_nonneg.mpr hp.le) (mul_nonneg hd hz)
    (by linarith only [mul_le_mul_of_nonneg_left hz' hd,h2])
    (c:=c*z) (by linarith only [mul_le_mul_of_nonneg_right h1 hz])
    (f:=fun j => moment (M.a j) p) (s:=fun j => winnerCost q p (M.a j)) (h.basic hp hu)
    (fun j => hs _ (M.unit j)) ?_ (h.winner_bound q p)
  intro j
  unfold winnerCost
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem pad_log_lift (hm : 2 ≤ m)
    (hc : 0 < c) (hs : ∀ a : Fin (m+1) → ℝ, energy a = 1 →
      entropy a + c*padCost a ≤ entropy (flat m)) (hv : unit v) :
    entropyH v + reduced c * padPenalty v ≤ entropy (flat m) := by
  obtain ⟨l,M,h⟩ := represent (by omega) v hv
  have hr := one_branch h hm (by norm_num : (0:ℝ) ≤ 1) (reduced_pos hc).le
    (min_le_left _ _) (c:=c) (min_le_right _ _)
    (x:=entropyH v) (f:=fun j => entropy (M.a j)) (s:=fun j => padCost (M.a j))
    (by simpa only [one_mul] using h.log_jensen) (A:=entropy (flat m))
    (fun j => by simpa only [one_mul] using hs _ (M.unit j))
    (fun _ => min_le_right _ _) (h.pad_bound)
  simpa only [one_mul,padPenalty] using hr

end EK.Hilbert
