import EvenKhintchine.FivePower

noncomputable section
namespace EK.Five
open Real Finset Transition
variable {a : Vec} {p q : ℝ}

theorem high_log (ha : ∑ i,a i^2=1) (hl : 2 ≤ ∑ i,|a i|) :
    entropy a ≤ max (entropy (flat 4) - padCost a/64000000)
      (entropy (flat 5)-Transition.cost a (flat 5)/64000000) := by
  apply Lattice.branch_log (by decide : 0 < 4) ha
  intro p hp hu
  rw [max_comm]
  convert! high_cost ha hl hp hu using 2 <;> ring

theorem log_zero (ha : ∑ i,a i^2=1) :
    entropy a ≤ entropy (flat 4) ∧ (entropy a = entropy (flat 4) → ∃ i,a i = 0) := by
  rcases le_total (∑ i, |a i|) 2 with hl|hl
  · obtain ⟨i,-,hh⟩ := low_bound ha hl
    refine ⟨by linarith [sq_nonneg (a i)],fun he => ⟨i,sq_eq_zero_iff.mp ?_⟩⟩
    linarith [sq_nonneg (a i)]
  have h1 := high_log ha hl
  have h2 := Lattice.entropy_separation (by decide : 2 ≤ 4) (by decide)
  have h3 := Lattice.zero_pos (by decide : 2 ≤ 4) (by decide)
  have h4 : entropy (flat 5)-Transition.cost a (flat 5)/64000000 < entropy (flat 4) := by
    push_cast at h2
    linarith only [h2,h3,cost_nonneg a (flat 5)]
  have h5 := padCost_nn a
  refine ⟨h1.trans (max_le (by linarith) h4.le),fun he => ?_⟩
  rw [he] at h1
  have h6 := (le_max_iff.mp h1).resolve_right h4.not_ge
  obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => Transition.cost a (pad j))
  have hz : padCost a = 0 := by linarith
  rw [padCost,hj] at hz
  refine ⟨j,abs_eq_zero.mp ?_⟩
  rw [cost_zero hz,pad,if_pos rfl]

theorem equality_zero (ha : ∑ i,a i^2=1) (h : IsPad a ∨ IsPair a) : ∃ i,a i=0 := by
  rcases h with ⟨j,hj⟩|h
  · refine ⟨j,abs_eq_zero.mp ?_⟩
    rw [hj,pad,if_pos rfl]
  by_contra! hn
  have h0 (i) : a i^2=1/2 := (h i).resolve_left (pow_ne_zero 2 (hn i))
  norm_num [h0] at ha

theorem logarithmic (a : Vec) (ha : ∑ i,a i^2=1) :
    entropy a ≤ log 2/2 ∧ (entropy a = log 2/2 ↔ IsPad a ∨ IsPair a) := by
  rw [← four_tie.2.2.2]
  obtain ⟨h,h'⟩ := log_zero ha
  exact ⟨h,fun he => (boundary_five_log a ha (h' he)).2.mp he,
    fun he => (boundary_five_log a ha (equality_zero ha he)).2.mpr he⟩

def pair : Vec := Fin.cons 0 padded

theorem pair_test (hq : Crossing 4 q) (hp : 2 < p) (hu : p ≤ q) :
    (∑ i,pair i^2)=1 ∧ 0 < Transition.dist pair ∧
      Best 4 p - moment pair p = ((2:ℝ)^((p-2)/2)-1)^2/2 := by
  have ha : ∑ i,pair i^2=1 := by simpa [pair,Fin.sum_univ_succ] using four_tie.1
  refine ⟨ha,?_,?_⟩
  · refine (dist_nonneg pair).lt_of_ne (fun he => ?_)
    have hh : moment pair p < moment (flat 4) p := by
      have h0 := one_lt_rpow (by norm_num : (1:ℝ)<2) (half_pos (sub_pos.mpr hp))
      rw [pair,moment_zero_cons,← sub_pos,four_pair_gap hp]
      exact half_pos (sq_pos_of_pos (sub_pos.mpr h0))
    rcases dist_zero he.symm with hf|hf
    · have h := hf 0
      simp [pair] at h
      exact (by positivity : 0 < √(5:ℝ)).ne h
    · exact hh.ne (padded_eq hf p)
  · have h : moment (flat 5) p ≤ moment (flat 4) p := by
      rcases hu.eq_or_lt with rfl|h
      · exact hq.tie.le
      exact (hq.below p hp h).le
    rw [Best,max_eq_right h,pair,moment_zero_cons,four_pair_gap hp]

end EK.Five

namespace EK.Hilbert
open Real Transition

theorem log_five {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin 5 → H} (hv : unit v) :
    entropyH v ≤ log 2/2 ∧ (entropyH v = log 2/2 ↔ OnLine v ∧
      (IsPad (lengths v) ∨ IsPair (lengths v))) := by
  refine lift_log (by decide) Five.logarithmic ?_ hv
  rintro a (h|h)
  · exact support_pad (by decide) h
  · exact support_pair h

end EK.Hilbert
