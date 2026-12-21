import CrossLaw
import Partition

noncomputable section
open Finset Matrix Real
open scoped Matrix

namespace Mass.SupportBox
open Discrete Info
variable {n r : ℕ} {A : Mat r n} {p : Fin n → Law} {b : Vec r} {l u : Vec n}

theorem expectedQuad (h : SupportBox p l u) (B : Sq n) :
    ∑ x ∈ Icc l u, quad B (liftV x - means p) * joint p x =
    ∑ i, B i i * (p i).variance := by
  simp only [quad,mulVec,dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ i)]
  · have e := h.single i (fun k => Trunc.x (p i) k ^ 2)
    rw [show (p i).variance = _ from e.symm,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Pi.sub_apply,liftV,means,Trunc.x]
    ring
  · intro j _ ne
    have e := congrArg (fun t => B i j * t) (h.orthogonal i j ne.symm)
    simp only [mul_zero,mul_sum] at e
    rw [← e]
    apply sum_congr rfl
    intro x _
    simp only [Pi.sub_apply,liftV,means,Trunc.x]
    ring

theorem expectedLogCell (h : SupportBox p l u) (hb : Central A p b) :
    ∑ y ∈ (Icc l u).image A.mulVec,
      log (cell (S A p)⁻¹ (y-b)) * Info.push (Icc l u) (joint p) A.mulVec y =
        -(r:ℝ)/2 := by
  have H (x : Vec n) : liftV (A *ᵥ x - b) = liftA A *ᵥ (liftV x - means p) := by
    change liftA A *ᵥ means p = liftV b at hb
    rw [mulVec_sub,liftAction,hb]
    ext i
    simp [liftV]
  have e := expect (Icc l u) (joint p) A.mulVec
    (fun y => log (cell (S A p)⁻¹ (y-b)))
  rw [sum_congr rfl fun y _ => mul_comm _ (Info.push _ _ _ y),e]
  rw [sum_congr rfl fun x _ => mul_comm (joint p x) _]
  simp only [cell,log_exp,H,pullQuad,div_mul_eq_mul_div,neg_mul,add_mul,← sum_div,
    sum_neg_distrib,sum_add_distrib,h.expectedQuad,inverseTrace,← mul_sum,h.norm]
  ring

theorem projectedEntropy (h : SupportBox p l u) (hb : Central A p b) :
    Discrete.entropy (mapLaw (joint p) A.mulVec) ≤ budget A p := by
  have hp : OnSet (Icc l u) (joint p) := ⟨nn p,h.zeroOutside,h.norm⟩
  have m := pushLaw hp A.mulVec
  let W := fun y => cell (S A p)⁻¹ (y-b)
  have g := variational (W := W) m (fun _ _ => exp_pos _)
  rw [mapOnSet hp,entOnSet m]
  rw [h.expectedLogCell hb] at g
  have pos : 0 < ∑ y ∈ (Icc l u).image A.mulVec, W y :=
    sum_pos (fun _ _ => exp_pos _) (lawMember m)
  have k := g.trans (log_le_log pos (cellSum A p _ b))
  have D := detPositive A p
  unfold normalizer at k
  rw [log_mul (by positivity) (by positivity),log_pow,log_sqrt (by positivity),
    log_sqrt D.le] at k
  unfold budget
  rw [log_mul (show 2*π ≠ 0 by positivity) (exp_pos _).ne',log_exp]
  linarith

end Mass.SupportBox
