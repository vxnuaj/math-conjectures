import EvenKhintchine.FinitePhase

/-! Sharp order of stability relative to one winning family at every odd length. -/
noncomputable section
namespace EK.Transition
open Real Finset Set
variable {m k : ℕ} {q p c : ℝ}

def orderCap (m : ℕ) (p : ℝ) : ℝ := if m=4 then p-2 else 1

def winnerOrder (k : ℕ) (q p : ℝ) :=
  min (orderCap (lengthE k) p) (phaseDistance k q p)

theorem order_range (k : ℕ) (q : ℝ) (hp : p ∈ Ioo (2:ℝ) 3) :
    winnerOrder k q p ∈ Icc (0:ℝ) 1 := by
  have h : orderCap (lengthE k) p ∈ Icc (0:ℝ) 1 := by
    unfold orderCap;split <;> constructor <;> linarith [hp.1,hp.2]
  exact ⟨le_min h.1 (phaseDistance_nn ..),(min_le_left ..).trans h.2⟩

theorem pair_distance : 1/16 ≤ padCost Five.pair := by
  apply le_inf'
  intro j _
  have ht := single_le_sum (s:=univ) (f:=fun i => (Five.pair i^2-pad j i^2)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (1:Fin 5))
  have h0 : Five.pair 1^2 = 1/2 := by
    change (√2/2)^2 = (1:ℝ)/2
    rw [div_pow,sq_sqrt (by norm_num)];norm_num
  apply le_add_of_le_of_nonneg (le_trans _ ht) (by positivity)
  rw [h0,pad]
  split
  · norm_num
  · rw [div_pow,sq_sqrt (by positivity)]
    norm_num

theorem pair_cap (hq : Crossing 4 q) (hp : 2 < p) (hu : p ≤ q)
    (h : WinnerBound 4 q p c) : c ≤ 2*(p-2) := by
  obtain ⟨ha,_,ht⟩ := Five.pair_test hq hp hu
  have hh := h Five.pair ha
  rw [winnerCost,if_pos hu] at hh
  have h1 : 0 < (p-2)/2 := by linarith
  have h2 := Pair.gain_upper h1 (by linarith [hq.inside.2])
  have h3 : 0 ≤ Pair.gain ((p-2)/2) :=
    sub_nonneg.mpr (one_le_rpow (by norm_num) h1.le)
  have h4 := pow_le_pow_left₀ h3 h2 2
  unfold Pair.gain at h4
  by_contra! hc
  have hc' : 0 ≤ c := by linarith
  have hh' := mul_le_mul_of_nonneg_left pair_distance (mul_nonneg (sub_nonneg.mpr hp.le) hc')
  linarith only [mul_lt_mul_of_pos_left hc (sub_pos.mpr hp),hh',hh,ht,h4]

theorem order_cap (hm : 2 ≤ m) (he : Even m) (hq : Crossing m q)
    (hp : p ∈ Ioo (2:ℝ) 3) (h : WinnerBound m q p c) :
    c ≤ 256*orderCap m p := by
  have ht := winner_cap hm hp.1 hp.2 h
  unfold orderCap
  split
  · next h4 =>
    subst m
    rcases le_or_gt p q with hu|hu
    · linarith [pair_cap hq hp.1 hu h,hp.1]
    obtain ⟨r,hr,hl,-⟩ := Lattice.all_crossing hm he
    have h' := (hr.unique hq.inside.1 hq.inside.2).mp hq.tie
    linarith
  linarith

theorem all_winner :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ k q, Crossing (lengthE k) q → ∀ p ∈ Ioo (2:ℝ) 3,
      WinnerBound (lengthE k) q p (d * winnerOrder k q p) ∧
      ∀ c, WinnerBound (lengthE k) q p c → c ≤ B * winnerOrder k q p := by
  obtain ⟨b,B,hb,hB,hs⟩ := all_separation
  let d := min (1/128000000) (b/8)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  refine ⟨d,max 256 B,hd,by positivity,?_⟩
  intro k q hq p hp
  have hm : 2 ≤ lengthE k := by unfold lengthE;omega
  have ht := hs k q hq
  obtain ⟨hz,hz'⟩ := order_range k q hp
  have he := even_E k
  have h0 := sub_pos.mpr hp.1
  have h1 := min_le_left (orderCap (lengthE k) p) (phaseDistance k q p)
  have h2 : winnerOrder k q p ≤ phaseDistance k q p := min_le_right ..
  constructor
  · have h3 : 2*(d*winnerOrder k q p) ≤ oddRate (lengthE k) p := by
      have hh := mul_le_mul_of_nonneg_right (show d ≤ 1/128000000 from min_le_left ..) hz
      change winnerOrder k q p ≤ orderCap (lengthE k) p at h1
      unfold oddRate
      unfold orderCap at h1
      split <;> rename_i h <;> simp only [h,if_true,if_false] at h1 <;> linarith only [hh,h1]
    have h4 : 8*(d*winnerOrder k q p) ≤ b*phaseDistance k q p := by
      linarith only [mul_le_mul_of_nonneg_right (show d ≤ b/8 from min_le_right ..) hz,
        mul_le_mul_of_nonneg_left h2 hb.le]
    have h5 := winner_from_scale hq hp (all_split hm he hp.1 hp.2) zero_le_one
      (b:=b*phaseDistance k q p) (by rw [mul_one];exact (ht p hp).1)
      (mul_nonneg hd.le hz) h3 h4
    simpa only [min_self,mul_one] using h5
  intro c hc
  rcases le_total (orderCap (lengthE k) p) (phaseDistance k q p) with h|h
  · rw [winnerOrder,min_eq_left h]
    rw [winnerOrder,min_eq_left h] at hz
    exact (order_cap hm he hq hp hc).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hz)
  rw [winnerOrder,min_eq_right h] at hz' ⊢
  exact (winner_necessary hq hp hc ht hz').trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (phaseDistance_nn ..))

end EK.Transition

namespace EK.Hilbert
open Transition
universe u

theorem all_odd_winner :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ k q, Crossing (lengthE k) q →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H],
      ∀ p ∈ Set.Ioo (2:ℝ) 3,
        VectorWinner H (lengthE k) q p (d*winnerOrder k q p) ∧
        ∀ c, VectorWinner H (lengthE k) q p c → c ≤ B*winnerOrder k q p := by
  obtain ⟨d,B,hd,hB,hs⟩ := all_winner
  refine ⟨reduced d,B,reduced_pos hd,hB,?_⟩
  intro k q hq H _ _ _ p hp
  have hm : 2 ≤ lengthE k := by unfold lengthE;omega
  obtain ⟨hz,hz'⟩ := order_range k q hp
  obtain ⟨h1,h2⟩ := hs k q hq p hp
  exact ⟨fun _ hv => winner_lift hm hp.1 (by linarith [hp.2]) hd hz hz' h1 hv,
    fun _ hc => h2 _ (winner_restrict hc)⟩

end EK.Hilbert
