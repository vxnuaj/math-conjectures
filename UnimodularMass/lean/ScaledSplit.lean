import FourBound

noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass
variable {r n : ℕ}
namespace Four
def prec (A : Mat r n) (p : Fin n → Law) := (3/4:ℝ) • (S A p)⁻¹

def scale (A : Mat r n) (p : Fin n → Law) := normalizer A p * √((4/3:ℝ)^r)

theorem scaledCell (A : Mat r n) (p : Fin n → Law) (s : Finset (Vec r)) (b : Vec r) :
    ∑ y ∈ s, cell (prec A p) (y-b) ≤ scale A p := by
  have pos : (prec A p).PosDef := (pd A p).inv.smul (by norm_num : (0:ℝ) < 3/4)
  have e := gridGaussian pos (s.image (fun y => y-b))
  rw [sum_image (by intro y _ z _ h; exact sub_left_inj.mp h),prec,det_smul,Fintype.card_fin,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,show (3/4:ℝ) = (4/3:ℝ)⁻¹ by norm_num,
    inv_pow,← mul_inv, sqrt_inv,div_inv_eq_mul,sqrt_mul (show 0 ≤ (4/3:ℝ)^r by positivity),show (4/3:ℝ)⁻¹ = 3/4 by norm_num] at e
  unfold scale normalizer
  rw [mul_assoc,mul_comm (√(S A p).det)]
  exact e

theorem expected {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n} (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) a ≤
      part A h.doubleBox.doubled (l+l+(l+l)) (u+u+(u+u)) (b+b+(b+b)) t) :
    ∑ q ∈ halves A (l+l) (u+u) (b+b), (3/4 * charge A p q) * W h.doubled a q ≤
      r * ∑ q ∈ halves A (l+l) (u+u) (b+b), W h.doubled a q := by
  simp only [mul_assoc,← mul_sum]
  have H := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (fourVar h tu hb m i) (pullNN A (pd A p).inv i)
  simp only [charge,pullQuad,add_mul,sum_add_distrib,meanEnergy,← mul_sum]
  have NN : 0 ≤ ((S A p)⁻¹).trace := sum_nonneg fun i _ => (pd A p).inv.diag_pos.le
  have N : 0 ≤ ∑ q ∈ halves A (l+l) (u+u) (b+b), W h.doubled a q :=
    sum_nonneg fun q _ => Wnn _ _ _
  simp only [← mul_assoc,mul_comm _ (4/3:ℝ),← sum_mul] at H
  simp only [mul_assoc (4/3:ℝ),← mul_sum,inverseTrace] at H
  linarith only [H,mul_nonneg NN N]

theorem splitCentral {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (ref : Fin n → Law) (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) {t : Vec n} (ht : A *ᵥ t = b+b) :
    ∑ x ∈ splitSet l u t, exp (-(3/4 * charge A ref (x,t-x))/2) * (joint p x * joint p (t-x)) ≤
    scale A ref * ∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x) := by
  let s := splitSet l u t
  let Y := s.image A.mulVec
  let R (y) := ∑ x ∈ fiber A s y, joint p x * joint p (t-x)
  have c (y) : R y ≤ R b := by
    have e := weightedCenter tu (l ⊔ (t-u)) t (pairWeight (fun i => (p i).p) t) b y ht
      (fun i => (h.site i).profile _)
    simp only [count,wt,pairWeight,prod_mul_distrib] at e
    exact e
  have nnR : 0 ≤ R b := sum_nonneg fun x _ => mul_nonneg (nn p x) (nn p (t-x))
  rw [← sum_fiberwise_of_maps_to (g := A.mulVec) (s := s) (t := Y)
    (fun x hx => mem_image_of_mem _ hx)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scaledCell A ref Y b) nnR)
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c y)
    (show 0 ≤ cell (prec A ref) (y-b) from (exp_pos _).le))
  unfold R
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro x hx
  rw [charge,projectedDelta ht,(mem_filter.mp hx).2]
  simp only [cell,prec,quad,smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul]
  congr 1; ring_nf

theorem splitPoint {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (ref : Fin n → Law) (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) {t : Vec n} (ht : A *ᵥ t = b+b)
    (a d : Param n) :
    ∑ x ∈ splitSet l u t, (1 + diffTilt p a d (x+(t-x)) +
        ((r:ℝ) - (3/4 * charge A ref (x,t-x)))/2) * W p a (x,t-x) ≤
    (scale A ref * exp (r/2)) *
      ((∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x)) * factor2 p d t) := by
  rw [mul_right_comm (scale _ _) (exp _),← mul_assoc,mul_right_comm _ (factor2 p d t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (splitCentral ref h tu ht) (exp_pos _).le) (show 0 ≤ factor2 p d t from (exp_pos _).le))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro x _
  simp only [W,add_sub_cancel]
  let e := diffTilt p a d t + ((r:ℝ) - (3/4 * charge A ref (x,t-x)))/2
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 1 + diffTilt p a d t + ((r:ℝ) - (3/4 * charge A ref (x,t-x)))/2 ≤ exp e by
      have g := add_one_le_exp e; unfold e at g ⊢; linarith)
    (mul_nonneg (mul_nonneg (nn p _) (nn p _)) (exp_pos _).le)) ?_
  have E : exp e * factor2 p a t =
      exp (-(3/4 * charge A ref (x,t-x))/2) * exp (r/2) * factor2 p d t := by
    simp only [factor2,← exp_add,e,diffTilt,sub_dotProduct]
    congr 1; ring
  exact le_of_eq (by rw [mul_left_comm, E]; ring)

theorem scaledProduct {A : Mat r n} {p ref : Fin n → Law} {l u : Vec n} {b : Vec r} (h : SupportBox p l u) {a : Param n} (tu : A.IsTotallyUnimodular) 
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (E : ∑ q ∈ halves A l u b, (3/4 * charge A ref q) * W p a q ≤
      r * ∑ q ∈ halves A l u b, W p a q) (d : Param n) :
    part A h.doubled (l+l) (u+u) (b+b) a ≤
      scale A ref * exp (r/2) * part A p l u b d ^ 2 := by
  let s := halves A l u b
  calc
    _ ≤ ∑ q ∈ s, (1 + diffTilt p a d (q.1+q.2) +
        ((r:ℝ) - (3/4 * charge A ref q))/2) * W p a q := by
      simp only [s,add_mul,one_mul,div_mul_eq_mul_div,sub_mul,sum_add_distrib,← sum_div,
        sum_sub_distrib,← mul_sum,h.tiltCancel m d,← h.pairNorm A b a]
      simp only [div_mul_eq_mul_div,← sum_div] at E
      linarith [E]
    _ ≤ _ := by
      rw [byTotals,byOutput,mul_sum]
      exact sum_le_sum (fun t ht => splitPoint ref h tu (mem_filter.mp ht).2 a d)

open SupportBox in
theorem scaledBound {A : Mat r n} {p ref : Fin n → Law} {l u : Vec n} {b : Vec r} (h : SupportBox p l u) {a : Param n} (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (E : ∑ q ∈ halves A l u b, (3/4 * charge A ref q) * W p a q ≤
      r * ∑ q ∈ halves A l u b, W p a q) (d : Param n) :
    2 * -log (part A p l u b d) ≤
      -log (part A h.doubled (l+l) (u+u) (b+b) a) + budget A ref + r * log (4/3) / 2 := by
  have e := log_le_log (h.doubleBox.partPos tu (h.doubleCentral hb) a) (scaledProduct h tu m E d)
  have D := detPositive A ref
  have pos := h.partPos tu hb d
  unfold scale normalizer at e
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_exp,log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_pow,log_mul (by positivity) (by positivity),log_pow,log_sqrt (by positivity),
    log_sqrt D.le] at e
  unfold budget
  rw [log_mul (show 2*π ≠ 0 by positivity) (exp_pos _).ne',log_exp]
  push_cast at e
  linarith

end Four
end Mass
