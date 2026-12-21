import EvenKhintchine.TieDistance
import EvenKhintchine.TwoBest

noncomputable section
namespace EK.Tie
open Real Finset Five Cube Transition
variable {p : ℝ}

def sharpCoeff (p : ℝ) := 2*Pair.gain (p/2-1)^2
def spare (p : ℝ) := Pair.gain (p/2-1)*(1-Pair.gain (p/2-1))/5000000

theorem spare_pos (hp : 2 < p) (hu : p < 4) : 0 < spare p := by
  have hd : 0 < p/2-1 := by linarith
  have hr := rays hd (by linarith) (show 1+Pair.gain (p/2-1)=(2:ℝ)^(p/2-1) by unfold Pair.gain;ring)
  unfold spare
  exact div_pos (mul_pos hr.pos (sub_pos.mpr hr.high)) (by norm_num)

theorem low_tie {a : Vec} (ha : energy a=1) (hl : ∑ i,|a i| ≤ 2) :
    ∃ b, target b ∧ ∀ p : ℝ, 2 < p → p < 4 →
      moment a p + sharpCoeff p*((∑ i,a i^4)-1/4)+spare p*distance a b ≤ moment (flat 4) p := by
  let e := Tuple.sort (fun i => -(a i^2))
  have hs : Antitone (fun i => (a ∘ e) i ^ 2) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(a i^2)) hij)
  have h1 : ∑ i, (a ∘ e) i^2 = 1 := (Equiv.sum_comp e (fun i => a i^2)).trans ha
  have h2 : ∑ i, |(a ∘ e) i| ≤ 2 := (Equiv.sum_comp e (fun i => |a i|)).trans_le hl
  obtain ⟨b,hb,hd⟩ := sorted_near h1 hs
  obtain ⟨ht,he⟩ := reindex (a:=a) e hb
  refine ⟨_,ht,fun p hp hu => ?_⟩
  have h := sorted_exact h1 h2 hs hp hu
  rw [he]
  dsimp only at h
  rw [moment_perm,show (∑ i,(a ∘ e) i^4)=∑ i,a i^4 from Equiv.sum_comp e (fun i => a i^4)] at h
  have hi := mul_le_mul_of_nonneg_left hd (spare_pos hp hu).le
  unfold spare Pair.gain at hi
  unfold sharpCoeff spare Pair.gain
  linarith only [h,hi]

def extend (a : Fin 4 → ℝ) : Vec := Fin.cons 0 a

theorem extend_unit {a : Fin 4 → ℝ} (ha : energy a=1) : energy (extend a)=1 := by
  simpa [extend,energy,Fin.sum_univ_succ] using ha

theorem extend_sum {a : Fin 4 → ℝ} (ha : energy a=1) : ∑ i,|extend a i|≤2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun _ => (1:ℝ))
  norm_num [show ∑ i,a i^2=1 from ha] at h
  rw [Fin.sum_univ_succ]
  simp only [extend,Fin.cons_zero,abs_zero,Fin.cons_succ,zero_add]
  nlinarith

theorem extend_fourth {a : Fin 4 → ℝ} (ha : energy a=1) :
    (∑ i,extend a i^4)-1/4=defect a := by
  rw [defect_as_sum (by decide) _ ha]
  simp only [extend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_pow
    (by decide : (4:ℕ) ≠ 0),zero_add,← pow_mul,show 2*2=(4:ℕ) by decide]
  norm_num

theorem four_margin {a : Fin 4 → ℝ} (ha : energy a=1) :
    ∃ b, target b ∧ ∀ p : ℝ, 2 < p → p < 4 →
      moment a p + sharpCoeff p*defect a+spare p*distance (extend a) b ≤ moment (flat 4) p := by
  obtain ⟨b,hb,hh⟩ := low_tie (extend_unit ha) (extend_sum ha)
  refine ⟨b,hb,fun p hp hu => ?_⟩
  have h := hh p hp hu
  rw [extend_fourth ha,show moment (extend a) p=moment a p from moment_zero_cons a p] at h
  exact h

theorem zero_four {a : Fin 4 → ℝ} {b : Vec} (ha : energy a=1) (ht : target b)
    (h : distance (extend a) b=0) : IsFlat a ∨ IsPair a := by
  rcases ht.2.2 with h0|h0
  · right
    intro i
    have hi := h0 i.succ
    rw [← zero h] at hi
    simpa [extend] using hi
  · left
    rw [← defect_zero,← extend_fourth ha]
    have hh := nz_fourth ht.1 h0
    simp only [show ∀ i,extend a i^4 = b i^4 by
      intro i;rw [show (4:ℕ)=2*2 by decide,pow_mul,zero h,pow_mul],hh,sub_self]

theorem scalar_four (a : Fin 4 → ℝ) (ha : energy a=1) (hp : 2 < p) (hu : p < 4) :
    moment a p+sharpCoeff p*defect a ≤ moment (flat 4) p ∧
      (moment a p+sharpCoeff p*defect a = moment (flat 4) p ↔ IsFlat a ∨ IsPair a) := by
  obtain ⟨b,hb,h⟩ := four_margin ha
  have hh := h p hp hu
  have hs := spare_pos hp hu
  have hn := distance_nn (extend a) b
  refine ⟨(le_add_of_nonneg_right (mul_nonneg hs.le hn)).trans hh,fun he =>
    zero_four ha hb (le_antisymm (le_of_mul_le_mul_left ?_ hs) hn),?_⟩
  · linarith only [he,hh]
  rintro (hf|hf)
  · rw [flat_eq hf,(defect_zero a).mpr hf,mul_zero,add_zero]
  obtain ⟨e,h0⟩ := pair_permutation a ha hf
  rw [moment_moduli (b:=padded ∘ e) h0,moment_perm,defect_as_sum (by decide) _ ha]
  have hv := nz_fourth ha (show supported a (1/2) from hf)
  simp only [← pow_mul,show 2*2=(4:ℕ) by decide,hv,sharpCoeff,Pair.gain]
  have he := four_pair_gap hp
  rw [show (p-2)/2=p/2-1 by ring] at he
  push_cast
  linarith only [he]

theorem best_scalar (hp : 2 < p) (hu : p < 4) (c : ℝ) :
    Hilbert.ScalarBound 4 p c ↔ (p-2)*c ≤ sharpCoeff p := by
  constructor
  · intro h
    have hh := h padded four_tie.1
    rw [four_tie.2.1] at hh
    have he := four_pair_gap hp
    rw [show (p-2)/2=p/2-1 by ring] at he
    unfold sharpCoeff Pair.gain;linarith only [he,hh]
  · intro h a ha
    linarith only [(scalar_four a ha hp hu).1,
      mul_le_mul_of_nonneg_right h (show 0 ≤ defect a by unfold defect;positivity)]

end EK.Tie
