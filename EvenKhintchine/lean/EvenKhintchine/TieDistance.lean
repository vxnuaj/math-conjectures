import EvenKhintchine.TieBase
import EvenKhintchine.FiveLowCost

noncomputable section
namespace EK.Tie
open Real Finset Cube Transition Five
variable {a : Vec} {p : ℝ}

private theorem pair_dist (ha : ∑ i,a i^2=1) (hs : Antitone (fun i => a i^2))
    (h : 1/10 ≤ a 1^2-a 2^2) : distance a topPair ≤ 25000*firstCost a := by
  let t := firstCost a
  let r := a 2^2
  let A := a 0^2-a 1^2
  have h1 : A^2 ≤ t := by
    unfold t firstCost A
    linarith only [sq_nonneg (a 2^2-a 3^2),sq_nonneg (a 4),
      mul_nonneg (sq_nonneg (a 1^2-a 2^2)) (sq_nonneg (a 2))]
  have hn := (sq_nonneg _).trans h1
  have h2 : r ≤ 100*t := by
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h 2) (sq_nonneg (a 2))
    unfold r t firstCost
    linarith only [hi,sq_nonneg (a 0^2-a 1^2),sq_nonneg (a 2^2-a 3^2),sq_nonneg (a 4)]
  have h3 : r ≤ 1 := (single_le_sum (f:=fun i => a i ^2)
    (fun _ _ => sq_nonneg _) (mem_univ 2)).trans ha.le
  have h4 : 0 ≤ r := sq_nonneg _
  have h5 : r^2 ≤ 100*t := (pow_le_of_le_one h4 h3 (by decide : (2:ℕ)≠0)).trans h2
  have h6 : 0 ≤ A := sub_nonneg.mpr (hs (by decide : (0:Fin 5) ≤ 1))
  have hi (i : Fin 5) : (|a i|-topPair i)^2 ≤ 5000*t := by
    rw [topPair]
    split_ifs with hlow
    · have he : |a i^2-1/2| ≤ A+3*r := by
        have ht : a 1^2 ≤ a i^2 := hs hlow
        have hu : a i^2 ≤ a 0^2 := hs (Fin.zero_le _)
        have hv : a 3^2 ≤ a 2^2 := hs (by decide : (2:Fin 5) ≤ 3)
        have hw : a 4^2 ≤ a 2^2 := hs (by decide : (2:Fin 5) ≤ 4)
        rw [sum5] at ha
        unfold A r
        rw [abs_le]
        constructor <;> linarith only [ha,ht,hu,hv,hw,sq_nonneg (a 2),
          sq_nonneg (a 3),sq_nonneg (a 4)]
      have hz := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at hz
      have hk : (1/√2:ℝ)^2=1/2 := by simp [sq_sqrt]
      have hh : 1/2 ≤ (|a i|+1/√2)^2 := by
        linarith only [hk,sq_nonneg |a i|,show 0 ≤ |a i| *(1/√2) by positivity]
      have hj := mul_le_mul_of_nonneg_right hh (sq_nonneg (|a i|-1/√2))
      rw [← mul_pow,← sq_sub_sq,sq_abs,hk] at hj
      linarith only [hz,hj,h1,h5,sq_nonneg (A-3*r),hn]
    rw [sub_zero,sq_abs]
    have hh : a i^2 ≤ r := hs (show 2 ≤ i by omega)
    linarith only [hh,h2,hn]
  have hh := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  push_cast at hh
  change (∑ i,(|a i|-topPair i)^2) ≤ 25000*t
  linarith only [hh]

private theorem flat_dist (ha : ∑ i,a i^2=1) (hs : Antitone (fun i => a i^2))
    (h : a 1^2-a 2^2 ≤ 1/10) : distance a (pad 4) ≤ 25000*firstCost a := by
  have hn := (sq_nonneg _).trans (firstCost_bound hs)
  have ht : secondCost a ≤ 100*firstCost a := by
    rcases le_total (1/100:ℝ) (a 2^2) with h0|h0
    · unfold firstCost secondCost
      linarith only [mul_le_mul_of_nonneg_left h0 (sq_nonneg (a 1^2-a 2^2)),
        sq_nonneg (a 0^2-a 1^2),sq_nonneg (a 2^2-a 3^2),sq_nonneg (a 4)]
    rw [sum5] at ha
    have h1 : 1/2 ≤ a 0^2-a 1^2 := by
      linarith only [ha,h,h0,show a 3^2 ≤ a 2^2 from hs (by decide : (2:Fin 5) ≤ 3),
        show a 4^2 ≤ a 2^2 from hs (by decide : (2:Fin 5) ≤ 4)]
    unfold firstCost secondCost
    have h2 : 0 ≤ a 1^2-a 2^2 := sub_nonneg.mpr (hs (by decide : (1:Fin 5) ≤ 2))
    linarith only [pow_le_pow_left₀ (by norm_num) h1 2,pow_le_pow_left₀ h2 h 2,
      sq_nonneg (a 2^2-a 3^2),sq_nonneg (a 4),
      mul_nonneg (sq_nonneg (a 1^2-a 2^2)) (sq_nonneg (a 2))]
  have hc := cost_sorted ha hs
  have he : 0 ≤ ∑ i,(a i^2-pad (4:Fin 5) i^2)^2 := by positivity
  unfold Transition.cost at hc
  unfold distance
  push_cast at hc
  linarith only [hc,he,ht,hn]

theorem sorted_near (ha : ∑ i,a i^2=1) (hs : Antitone (fun i => a i^2)) :
    ∃ b, target b ∧ distance a b ≤ 25000*firstCost a := by
  rcases le_total (1/10:ℝ) (a 1^2-a 2^2) with h|h
  · exact ⟨_,pair_target,pair_dist ha hs h⟩
  exact ⟨_,padded_target _,flat_dist ha hs h⟩

end EK.Tie
