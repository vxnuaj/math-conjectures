import EvenKhintchine.TieMean
import EvenKhintchine.FiveEnd

noncomputable section
namespace EK.Tie
open Real Finset Cube Hilbert Transition Five
variable {a : Vec} {p : ℝ}

theorem spare_linear (hp : 2 < p) (hu : p < 3) : (p-2)/320000000 ≤ spare p := by
  let d := p/2-1
  have hd : 0 < d := by unfold d;linarith
  have hg := Pair.gain_upper hd (by unfold d;linarith)
  have hl := Pair.gain_lower d
  have h1 : (p-2)/4 ≤ Pair.gain d := by
    have hh := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : 1/2 ≤ log 2) hd.le
    unfold d at *
    linarith only [hl,hh]
  have h2 : 1/2 ≤ 1-Pair.gain d := by unfold d at *;linarith
  change _ ≤ Pair.gain d*(1-Pair.gain d)/5000000
  linarith only [mul_le_mul_of_nonneg_left h2 (le_trans (by linarith) h1),h1,hp]

theorem five_log (a : Vec) (ha : energy a=1) :
    ∃ b, target b ∧ entropy a+distance a b/320000000 ≤ entropy (flat 4) := by
  have he := Lattice.entropy_separation (by decide : 2 ≤ 4) (by decide)
  have hw := Lattice.off_lower (by decide : Even 4) (by decide) zero_lt_one le_rfl
  simp only [rpow_one,Lattice.off_first (by decide : Even 4)] at hw
  push_cast at he hw
  have hh := one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 1/2)
  rcases le_total (∑ i,|a i|) 2 with h|h
  · obtain ⟨b,hb,h1⟩ := low_tie ha h
    refine ⟨b,hb,le_sub_iff_add_le.mp ?_⟩
    let q := distance a b/320000000
    have h2 : entropy a ≤ max (entropy (flat 4)-q) (entropy (flat 5)-q) := by
      apply Lattice.branch_log (by decide : 0 < 4) ha
      intro p hp hu
      apply le_max_of_le_left
      have h3 := mul_le_mul_of_nonneg_right (spare_linear hp hu) (distance_nn a b)
      have h4 : 0 ≤ sharpCoeff p := by unfold sharpCoeff;positivity
      unfold q
      linarith only [h1 p hp (by linarith),h3,mul_nonneg h4 (low_mass ha h)]
    exact h2.trans (max_le le_rfl (sub_le_sub (by linarith only [he,hw,hh]) le_rfl))
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => Transition.cost a (pad j))
  refine ⟨_,padded_target i,le_sub_iff_add_le.mp ?_⟩
  have ht : distance a (pad i) ≤ 5*padCost a := by
    rw [padCost,hi,Transition.cost,distance]
    push_cast
    linarith only [show 0 ≤ ∑ j,(a j^2-pad i j^2)^2 by positivity]
  apply (high_log ha h).trans
  exact max_le (by linarith only [ht]) (by
    linarith only [dist_le a ha (padded_target i),he,hw,hh,cost_nonneg a (flat 5)])

end EK.Tie

namespace EK.Hilbert
open Real Finset Cube Tie
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem five_log_rate {v : Fin 5 → H} (hv : unit v) :
    ∃ b, target b ∧ entropyH v + (rankLoss v+distance (lengths v) b)/359040000000 ≤ log 2/2 := by
  obtain ⟨l,M,h⟩ := represent (by decide) v hv
  choose t ht hh using fun i => five_log (M.a i) (M.unit i)
  obtain ⟨b,hb,h1⟩ := near_mean h ht
  have h2 := M.mean_mono hh
  simp only [div_eq_mul_inv,M.mean_add,M.mean_mul',M.mean_const,four_tie.2.2.2] at h2
  exact ⟨_,hb,by linarith only [h1,h2,h.log_jensen,M.var_nn]⟩

theorem four_log_rate {v : Fin 4 → H} (hv : unit v) :
    ∃ b, target b ∧ entropyH v + (rankLoss v+distance (extend (lengths v)) b)/359040000000 ≤ log 2/2 := by
  let w : Fin 5 → H := Fin.cons 0 v
  have hw : unit w := by simpa [w,unit,Fin.sum_univ_succ] using hv
  have h1 : rankLoss w = rankLoss v := by simp [w,rankLoss,Fin.sum_univ_succ]
  have h2 : lengths w = extend (lengths v) := by
    funext i;cases i using Fin.cases <;> simp [w,lengths,extend]
  have h3 : entropyH w = entropyH v := by
    have hs (s : Signs 4) (b : Bool) : sample w (Fin.cons b s) = sample v s := by
      simp [sample,w,Fin.sum_univ_succ]
    rw [entropyH,entropyH,avg_step]
    apply avg_congr
    intro s
    rw [hs,hs];ring
  simpa only [h1,h2,h3] using five_log_rate hw

end EK.Hilbert
