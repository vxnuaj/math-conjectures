import Energy

noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ}

def normalizer (A : Mat r n) (p : Fin n → Law) := (√(2*π))^r * √(S A p).det

theorem projectedDelta {A : Mat r n} {t : Vec n} {b : Vec r} (ht : A *ᵥ t = b+b)
    (x : Vec n) : liftA A *ᵥ delta (x,t-x) = liftV (A *ᵥ x - b) := by
  have e : delta (x,t-x) = liftV x - ((1:ℝ)/2) • liftV t := by
    ext i
    simp [delta,liftV]
    ring
  rw [e,mulVec_sub,mulVec_smul,liftAction,liftAction,ht]
  ext i
  simp [liftV]
  ring

theorem cellSum (A : Mat r n) (p : Fin n → Law) (s : Finset (Vec r)) (b : Vec r) :
    ∑ y ∈ s, cell (S A p)⁻¹ (y-b) ≤ normalizer A p := by
  have e := gridGaussian (pd A p).inv (s.image (fun y => y-b))
  rw [sum_image (by intro y _ z _ h; exact sub_left_inj.mp h),Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv,sqrt_inv,div_inv_eq_mul] at e
  exact e

theorem splitCentral {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) {t : Vec n} (ht : A *ᵥ t = b+b) :
    ∑ x ∈ splitSet l u t, exp (-charge A p (x,t-x)/2) * (joint p x * joint p (t-x)) ≤
    normalizer A p * ∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x) := by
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
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cellSum A p Y b) nnR)
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c y)
    (show 0 ≤ cell (S A p)⁻¹ (y-b) from (exp_pos _).le))
  unfold R
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro x hx
  rw [charge,projectedDelta ht,(mem_filter.mp hx).2]
  rfl

def diffTilt (p : Fin n → Law) (a d : Param n) (t : Vec n) :=
  (d-a) ⬝ᵥ (liftV t - (means p + means p))

theorem splitPoint {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) (tu : A.IsTotallyUnimodular) {t : Vec n} (ht : A *ᵥ t = b+b)
    (a d : Param n) :
    ∑ x ∈ splitSet l u t, (1 + diffTilt p a d (x+(t-x)) +
        ((r:ℝ) - charge A p (x,t-x))/2) * W p a (x,t-x) ≤
    (normalizer A p * exp (r/2)) *
      ((∑ x ∈ fiber A (splitSet l u t) b, joint p x * joint p (t-x)) * factor2 p d t) := by
  rw [mul_right_comm (normalizer _ _) (exp _),← mul_assoc,mul_right_comm _ (factor2 p d t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (splitCentral h tu ht) (exp_pos _).le) (show 0 ≤ factor2 p d t from (exp_pos _).le))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro x _
  simp only [W,add_sub_cancel]
  let e := diffTilt p a d t + ((r:ℝ) - charge A p (x,t-x))/2
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 1 + diffTilt p a d t + ((r:ℝ) - charge A p (x,t-x))/2 ≤ exp e by
      have g := add_one_le_exp e; unfold e at g ⊢; linarith)
    (mul_nonneg (mul_nonneg (nn p _) (nn p _)) (exp_pos _).le)) ?_
  have E : exp e * factor2 p a t =
      exp (-charge A p (x,t-x)/2) * exp (r/2) * factor2 p d t := by
    simp only [factor2,← exp_add,e,diffTilt,sub_dotProduct]
    congr 1; ring
  exact le_of_eq (by rw [mul_left_comm, E]; ring)

namespace SupportBox
variable {A : Mat r n} {p : Fin n → Law} {l u : Vec n} {b : Vec r}
    (h : SupportBox p l u) {a : Param n}
include h

theorem tiltCancel
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (d : Param n) :
    ∑ q ∈ halves A l u b, diffTilt p a d (q.1+q.2) * W p a q = 0 := by
  rw [h.pairMoment A b a (diffTilt p a d)]
  have e : means h.doubled = means p + means p := funext h.doubleMean
  simp only [diffTilt,← e,dotProduct,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← mul_sum]
  exact mul_eq_zero_of_right _ (stationary m i)

theorem splitProduct (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (d : Param n) :
    part A h.doubled (l+l) (u+u) (b+b) a ≤
      normalizer A p * exp (r/2) * part A p l u b d ^ 2 := by
  let s := halves A l u b
  calc
    _ ≤ ∑ q ∈ s, (1 + diffTilt p a d (q.1+q.2) +
        ((r:ℝ) - charge A p q)/2) * W p a q := by
      simp only [s,add_mul,one_mul,div_mul_eq_mul_div,sub_mul,sum_add_distrib,← sum_div,
        sum_sub_distrib,← mul_sum,h.tiltCancel m d,← h.pairNorm A b a]
      linarith [h.expectedCharge tu hb m]
    _ ≤ _ := by
      rw [byTotals,byOutput,mul_sum]
      exact sum_le_sum (fun t ht => splitPoint h tu (mem_filter.mp ht).2 a d)

def budget (A : Mat r n) (p : Fin n → Law) :=
  (log (S A p).det + r * log (2*π*exp 1))/2

theorem splitBound (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    (m : ∀ t, part A h.doubled (l+l) (u+u) (b+b) a ≤ part A h.doubled (l+l) (u+u) (b+b) t)
    (d : Param n) :
    2 * -log (part A p l u b d) ≤
      -log (part A h.doubled (l+l) (u+u) (b+b) a) + budget A p := by
  have e := log_le_log (h.doubleBox.partPos tu (h.doubleCentral hb) a) (h.splitProduct tu hb m d)
  have D := detPositive A p
  have pos := h.partPos tu hb d
  unfold normalizer at e
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) (by positivity),
    log_exp,log_mul (by positivity) (by positivity),log_pow,log_sqrt (by positivity),
    log_sqrt D.le] at e
  unfold budget
  rw [log_mul (show 2*π ≠ 0 by positivity) (exp_pos _).ne',log_exp]
  push_cast at e
  linarith

end SupportBox
end Mass
