import EvenKhintchine.FiveIdentity
import EvenKhintchine.FourRate
import EvenKhintchine.LatticeCrossing
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace EK.Five
open Real Finset Cube Transition Filter Topology
variable {a : Fin 5 → ℝ} {p : ℝ}

theorem es_five (a : Fin 5 → ℝ) :
    es a = chain (a 0^2-a 1^2) (a 1^2-a 2^2) (a 2^2-a 3^2) (a 3^2-a 4^2) (a 4^2) := by
  have hh : es a = ES.add (a 0^2) (ES.add (a 1^2) (ES.add (a 2^2)
      (ES.add (a 3^2) (ES.add (a 4^2) ⟨0,0,0,0,0⟩)))) := rfl
  rw [hh,chain]
  congr 1
  · ring
  congr 1
  · ring
  congr 1
  · ring
  congr 1
  ring

theorem four_value (hp : 2 < p) : moment (flat 4) p = ((2:ℝ)^(p/2))^2/8+1/2 := by
  have h1 : 1 < p/2 := by linarith
  have he := Four.formula_flat h1
  rw [show 2*(p/2)=p by ring] at he
  rw [he,div_rpow (by norm_num) (by norm_num),one_rpow]
  rw [show ((2:ℝ)^(p/2))^2 = (4:ℝ)^(p/2) by rw [sq,← mul_rpow (by norm_num) (by norm_num)];norm_num]
  field_simp
  ring

def firstCost (a : Fin 5 → ℝ) :=
  (a 0^2-a 1^2)^2+(a 2^2-a 3^2)^2+a 4^2+(a 1^2-a 2^2)^2*a 2^2

def secondCost (a : Fin 5 → ℝ) := (a 1^2-a 2^2)^2

theorem firstCost_bound (_hs : Antitone (fun i => a i^2)) : a 4^2 ≤ firstCost a := by
  unfold firstCost
  linarith only [sq_nonneg (a 0^2-a 1^2),sq_nonneg (a 2^2-a 3^2),
    mul_nonneg (sq_nonneg (a 1^2-a 2^2)) (sq_nonneg (a 2))]

theorem sorted_exact (ha : ∑ i,a i^2=1) (hl : ∑ i,|a i| ≤ 2)
    (hs : Antitone (fun i => a i^2)) (hp : 2 < p) (hu : p < 4) :
    let x := (2:ℝ)^(p/2-1)-1
    moment a p + 2*x^2*((∑ i,a i^4)-1/4)+x*(1-x)/200*firstCost a ≤ moment (flat 4) p := by
  let x := (2:ℝ)^(p/2-1)-1
  let d := p/2-1
  have hd : 0 < d := by unfold d;linarith
  have hh := rays hd (by unfold d;linarith) (show 1+x=(2:ℝ)^d by unfold d x;ring)
  have hx := hh.pos
  have he : 1+d = p/2 := by unfold d;ring
  have ht : 2+2*x=(2:ℝ)^(p/2) := by rw [← he,two_scale];unfold x d;ring
  have he1 : (es a).t=1 := (es_t a).trans ha
  have h1 := sub_nonneg.mpr (hs (by decide : (0:Fin 5) ≤ 1))
  have h2 := sub_nonneg.mpr (hs (by decide : (1:Fin 5) ≤ 2))
  have h3 := sub_nonneg.mpr (hs (by decide : (2:Fin 5) ≤ 3))
  have h4 := sub_nonneg.mpr (hs (by decide : (3:Fin 5) ≤ 4))
  have h5 := sq_nonneg (a 4)
  have hi := polynomial_identity x d (a 0^2-a 1^2) (a 1^2-a 2^2)
    (a 2^2-a 3^2) (a 3^2-a 4^2) (a 4^2)
  rw [← es_five,he,ht] at hi
  have hval : homogeneous (p/2) (2^(p/2)) (es a) =
      moment (flat 4) p - expected (p/2) (2^(p/2)) (es a) := by
    rw [four_value hp,homogeneous,expected,he1];ring
  rw [hval] at hi
  have h6 := residue_nn hh h1 h2 h3 h4 h5
  have h7 : (a 0^2-a 1^2)+2*(a 1^2-a 2^2)+3*(a 2^2-a 3^2)+4*(a 3^2-a 4^2)+5*a 4^2=1 := by
    simp only [Fin.sum_univ_succ] at ha
    change a 0^2+(a 1^2+(a 2^2+(a 3^2+(a 4^2+0))))=1 at ha
    linarith only [ha]
  have hv : ((a 0^2-a 1^2)+(a 1^2-a 2^2)+(a 2^2-a 3^2)+(a 3^2-a 4^2)+a 4^2)^2+
      ((a 1^2-a 2^2)+(a 2^2-a 3^2)+(a 3^2-a 4^2)+a 4^2)^2+
      ((a 2^2-a 3^2)+(a 3^2-a 4^2)+a 4^2)^2+((a 3^2-a 4^2)+a 4^2)^2+(a 4^2)^2 =
      ∑ i,a i^4 := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    change _ = a 0^4+(a 1^4+(a 2^4+(a 3^4+(a 4^4+0))))
    ring
  simp only [mainGap,h7,one_pow,mul_one,hv] at hi
  change moment a p+2*x^2*((∑ i,a i^4)-1/4)+x*(1-x)/200*firstCost a ≤ _
  unfold firstCost
  linarith only [hi,expected_upper a hl hp hu,h6]

theorem low_mass (ha : ∑ i,a i^2=1) (hl : ∑ i,|a i| ≤ 2) :
    0 ≤ (∑ i,a i^4)-1/4 := by
  have h (i) : 0 ≤ 16*a i^4-12*a i^2+4*|a i| := by
    have h1 : 0 ≤ 2*|a i| *(2*|a i|+2)*(2*|a i|-1)^2 := by positivity
    have h2 : 0 ≤ 16*|a i|^4-12*|a i|^2+4*|a i| := by linarith only [h1]
    rwa [Even.pow_abs (by decide : Even 4),sq_abs] at h2
  have hh := sum_nonneg (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,ha] at hh
  linarith only [hh,hl]

theorem secondCost_bound (ha : ∑ i,a i^2=1) :
    secondCost a ≤ 2*((∑ i,a i^4)-1/4)+a 4^2 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at ha ⊢
  change a 0^2+(a 1^2+(a 2^2+(a 3^2+(a 4^2+0))))=1 at ha
  change _ ≤ 2*(a 0^4+(a 1^4+(a 2^4+(a 3^4+(a 4^4+0))))-1/4)+_
  unfold secondCost
  linarith only [ha,sq_nonneg (a 0^2-1/4),sq_nonneg (a 3^2-1/4),
    sq_nonneg (a 1^2+a 2^2-1/2),sq_nonneg (a 4^2)]

theorem sorted_bound (ha : ∑ i, a i^2=1) (hl : ∑ i, |a i| ≤ 2)
    (hs : Antitone (fun i => a i^2)) (hp : 2 < p) (hu : p < 3) :
    moment a p + (p-2)/400000*firstCost a + (p-2)^2/1600000*secondCost a ≤ moment (flat 4) p := by
  let x := (2:ℝ)^(p/2-1)-1
  let d := p/2-1
  have hd : 0 < d := by unfold d;linarith
  have hr := rays hd (by unfold d;linarith) (show 1+x=(2:ℝ)^d by unfold d x;ring)
  have ht : (p-2)/4 ≤ x := by unfold d at hr;linarith only [hr.low]
  have hx : x ≤ 1/2 := by
    have h := hr.diff
    unfold d at h
    linarith
  have h1 : (p-2)^2/16 ≤ x^2 := by
    linarith only [pow_le_pow_left₀ (by linarith) ht 2]
  have h2 : (p-2)/8 ≤ x*(1-x) := by
    linarith only [ht,mul_le_mul_of_nonneg_left hx hr.pos.le]
  have h3 : 0 ≤ firstCost a := (sq_nonneg _).trans (firstCost_bound hs)
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 := mul_le_mul_of_nonneg_right h1 (low_mass ha hl)
  have h6 := mul_le_mul_of_nonneg_left ((secondCost_bound ha).trans
    (add_le_add le_rfl (firstCost_bound hs))) (sq_nonneg (p-2))
  have h7 := mul_le_mul_of_nonneg_right (show (p-2)^2 ≤ p-2 by nlinarith) h3
  have h8 := sorted_exact ha hl hs hp (by linarith : p < 4)
  change moment a p+2*x^2*((∑ i,a i^4)-1/4)+x*(1-x)/200*firstCost a ≤ _ at h8
  linarith only [h4,h5,h6,h7,h8,mul_nonneg (sq_nonneg (p-2)) (low_mass ha hl),
    mul_nonneg (sub_nonneg.mpr hp.le) h3]

theorem low_bound (ha : ∑ i, a i^2=1) (hl : ∑ i, |a i| ≤ 2) :
    ∃ j, (∀ p : ℝ, 2 < p → p < 3 →
      moment a p + (p-2)*(a j^2/400000) ≤ moment (flat 4) p) ∧
      entropy a + a j^2/400000 ≤ entropy (flat 4) := by
  let e := Tuple.sort (fun i => -(a i^2))
  have hs : Antitone (fun i => (a ∘ e) i ^ 2) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(a i^2)) hij)
  have h1 : ∑ i, (a ∘ e) i^2 = 1 := (Equiv.sum_comp e (fun i => a i^2)).trans ha
  have h2 : ∑ i, |(a ∘ e) i| ≤ 2 := (Equiv.sum_comp e (fun i => |a i|)).trans_le hl
  have hh (p) (hp : 2 < p) (hu : p < 3) :
      moment a p + (p-2)*(a (e 4)^2/400000) ≤ moment (flat 4) p := by
    have hb := sorted_bound h1 h2 hs hp hu
    rw [moment_perm] at hb
    have h3 : a (e 4)^2 ≤ firstCost (a ∘ e) := firstCost_bound hs
    have h4 : 0 ≤ secondCost (a ∘ e) := sq_nonneg _
    linarith only [hb,mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hp.le),
      mul_nonneg (sq_nonneg (p-2)) h4]
  refine ⟨e 4,hh,?_⟩
  have hd := (deriv_moment a).add (((hasDerivAt_id' (2:ℝ)).sub_const 2).mul_const (a (e 4)^2/400000))
  rw [one_mul] at hd
  apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right
    (deriv_moment (flat 4)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  simp only [smul_eq_mul,Pi.add_apply,sub_self,zero_mul,add_zero,second,ha,flat_unit (by decide : 0 < 4)]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (hh (2+t) (by linarith) (by linarith)) le_rfl) (by positivity)

end EK.Five
