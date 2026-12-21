import EvenKhintchine.FiveLow
import EvenKhintchine.FiveDistance

noncomputable section
namespace EK.Five
open Real Finset Transition
variable {a : Vec} {p : ℝ}

theorem gap_squares (ha : ∑ i,a i^2=1) (_hs : Antitone (fun i => a i^2)) :
    (a 0^2-a 3^2+a 4^2)^2 ≤ 4*(firstCost a + secondCost a) := by
  let d := a 0^2-a 1^2
  let e := a 1^2-a 2^2
  let f := a 2^2-a 3^2
  let g := a 4^2
  have h1 : g ≤ 1 := (single_le_sum (s:=univ) (f:=fun i => a i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ 4)).trans ha.le
  have h2 : g^2 ≤ g := pow_le_of_le_one (sq_nonneg _) h1 (by decide)
  have h3 : 0 ≤ e^2*a 2^2 := by positivity
  rw [show a 0^2-a 3^2+a 4^2 = d+e+f+g by unfold d e f g;ring]
  change (d+e+f+g)^2 ≤ 4*(d^2+f^2+g+e^2*a 2^2+e^2)
  linarith only [h2,h3,sq_nonneg (d-e),sq_nonneg (d-f),sq_nonneg (d-g),
    sq_nonneg (e-f),sq_nonneg (e-g),sq_nonneg (f-g)]

theorem gap_mean (ha : ∑ i,a i^2=1) (hs : Antitone (fun i => a i^2)) {i : Fin 5} (hi : i ≠ 4) :
    (a i^2-1/4)^2 ≤ 4*(firstCost a + secondCost a) := by
  have h0 : a i^2 ≤ a 0^2 := hs (Fin.zero_le _)
  have h1 : a 3^2 ≤ a i^2 := hs (show i ≤ 3 by omega)
  have h2 : a 3^2 ≤ a 2^2 := hs (by decide : (2:Fin 5) ≤ 3)
  have h3 : a 2^2 ≤ a 1^2 := hs (by decide : (1:Fin 5) ≤ 2)
  have h4 : a 1^2 ≤ a 0^2 := hs (by decide : (0:Fin 5) ≤ 1)
  apply le_trans _ (gap_squares ha hs)
  rw [sum5] at ha
  rw [← sq_abs (a i^2-1/4)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [sq_nonneg (a 4)],by linarith [sq_nonneg (a 4)]⟩) 2

theorem cost_sorted (ha : ∑ i,a i^2=1) (hs : Antitone (fun i => a i^2)) :
    Transition.cost a (pad (4:Fin 5)) ≤ 40*(firstCost a + secondCost a) := by
  let G := firstCost a + secondCost a
  have hg : a 4^2 ≤ G := (firstCost_bound hs).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hh (i : Fin 5) :
      (a i^2-pad (4:Fin 5) i^2)^2 ≤ 4*G ∧ (|a i|-pad (4:Fin 5) i)^2 ≤ 16*G := by
    rcases eq_or_ne i 4 with rfl|hi
    · rw [pad,if_pos rfl,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sub_zero,sq_abs]
      have h1 : a 4^2 ≤ 1 := (single_le_sum (s:=univ) (f:=fun i => a i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ 4)).trans ha.le
      constructor <;> nlinarith [sq_nonneg (a 4)]
    have ht : pad (4:Fin 5) i = 1/2 := by
      rw [pad,if_neg hi]
      push_cast
      rw [show √(4:ℝ)=2 by rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)];norm_num]
    rw [ht,show ((1:ℝ)/2)^2=1/4 by norm_num]
    have h1 : (a i^2-1/4)^2 ≤ 4*G := gap_mean ha hs hi
    refine ⟨h1,?_⟩
    have h2 : 1/4 ≤ (|a i|+1/2)^2 := by nlinarith [abs_nonneg (a i)]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (|a i|-1/2))
    rw [← mul_pow,← sq_sub_sq,sq_abs] at h3
    linarith only [h1,h3]
  have h1 := sum_le_sum (s:=univ) fun i _ => (hh i).1
  have h2 := sum_le_sum (s:=univ) fun i _ => (hh i).2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1 h2
  unfold Transition.cost
  push_cast at h1 h2 ⊢
  change _ ≤ 40*G
  linarith only [h1,h2,(sq_nonneg _).trans hg]

theorem permute_pad (e : Equiv.Perm (Fin 5)) (a : Vec) :
    padCost a ≤ Transition.cost (a ∘ e) (pad (4:Fin 5)) := by
  apply le_trans (inf'_le (fun j => Transition.cost a (pad j)) (mem_univ (e 4)))
  unfold Transition.cost
  conv_lhs =>
    lhs;rw [← Equiv.sum_comp e]
  conv_lhs =>
    rhs;lhs;rw [← Equiv.sum_comp e]
  simp [pad,e.injective.eq_iff]

theorem low_cost (ha : ∑ i,a i^2=1) (hl : ∑ i,|a i| ≤ 2)
    (hp : 2 < p) (hu : p < 3) :
    moment a p + (p-2)^2/64000000*padCost a ≤ moment (flat 4) p := by
  let e := Tuple.sort (fun i => -(a i^2))
  have hs : Antitone (fun i => (a ∘ e) i ^ 2) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(a i^2)) hij)
  have h1 : ∑ i, (a ∘ e) i^2 = 1 := (Equiv.sum_comp e (fun i => a i^2)).trans ha
  have h2 : ∑ i, |(a ∘ e) i| ≤ 2 := (Equiv.sum_comp e (fun i => |a i|)).trans_le hl
  have h3 := sorted_bound h1 h2 hs hp hu
  rw [moment_perm] at h3
  have h4 := (permute_pad e a).trans (cost_sorted h1 hs)
  have h5 : 0 ≤ firstCost (a ∘ e) := (sq_nonneg _).trans (firstCost_bound hs)
  have h6 : (p-2)^2 ≤ 4*(p-2) := by nlinarith
  linarith only [h3,mul_le_mul_of_nonneg_left h4 (sq_nonneg (p-2)),
    mul_le_mul_of_nonneg_right h6 h5]

end EK.Five
