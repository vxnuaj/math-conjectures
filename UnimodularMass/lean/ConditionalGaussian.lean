import SplitSurprise

noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Bisection
variable {n r : ℕ} {p : Fin n → Law} {l u : Vec n} {A : Mat r n} {b : Vec r}
  {t : Vec n} {a : Param n}

def volume (V : Sq r) := (√(2*π))^r * √V.det

theorem cellSum {V : Sq r} (hV : V.PosDef) (s : Finset (Vec r)) (b : Vec r) :
    ∑ y ∈ s, cell V⁻¹ (y-b) ≤ volume V := by
  have e := gridGaussian hV.inv (s.image (fun y => y-b))
  rw [sum_image (by intro y _ z _ h; exact sub_left_inj.mp h),Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv,sqrt_inv,div_inv_eq_mul] at e
  exact e

def energy (A : Mat r n) (V : Sq r) (v : Pair n) :=
  quad V⁻¹ (liftA A *ᵥ delta v) + (V⁻¹).trace / 12

theorem logCell {V : Sq r} (ht : A *ᵥ t = b+b) (x : Vec n) :
    log (cell V⁻¹ (A *ᵥ x-b)) = -energy A V (x,t-x)/2 := by
  rw [cell,log_exp,energy,projectedDelta ht]

variable (h : SupportBox p l u)
include h

theorem perTotal (ht : t ∈ totals A l u b) {V : Sq r} (hV : V.PosDef) :
    Info.H (splitSet l u t) (half h t) A.mulVec ≤ log (volume V) +
      (∑ x ∈ splitSet l u t, energy A V (x,t-x) * half h t x) / 2 := by
  let C (y) := cell V⁻¹ (y-b)
  have L := Info.pushLaw (halfLaw h ht) A.mulVec
  have g := Info.variational (W := C) L (fun y _ => exp_pos _)
  have s : 0 < ∑ y ∈ (splitSet l u t).image A.mulVec, C y :=
    sum_pos (fun _ _ => exp_pos _) (Info.lawMember L)
  have e := g.trans (log_le_log s (cellSum hV _ b))
  rw [sum_congr rfl fun y _ => mul_comm _ (Info.push _ _ _ y),
    Info.expect _ _ _ (fun y => log (C y))] at e
  rw [sum_congr rfl fun x _ => mul_comm (half h t x) _] at e
  simp only [C,logCell (V := V) (mem_filter.mp ht).2,div_mul_eq_mul_div,
    neg_mul,← sum_div,sum_neg_distrib] at e
  unfold Info.H
  linarith

theorem distribution (A : Mat r n) (b : Vec r) (a : Param n)
    (g : Vec n → Vec n → ℝ) :
    totalMean h A b a (fun t => ∑ x ∈ splitSet l u t, g t x * half h t x) =
    (∑ v ∈ halves A l u b, g (v.1+v.2) v.1 * W p a v) /
      part A h.doubled (l+l) (u+u) (b+b) a := by
  rw [totalMean,conditional]

theorem entropyBound (tu : A.IsTotallyUnimodular) (hb : Central A p b)
    {V : Sq r} (hV : V.PosDef)
    (e : ∑ v ∈ halves A l u b, energy A V v * W p a v ≤ r * ∑ v ∈ halves A l u b, W p a v) :
    entropy h A b a ≤ log (volume V) + (r:ℝ)/2 := by
  have z := h.doubleBox.partPos tu (h.doubleCentral hb) a
  have g := conditional h A b a (fun t x => energy A V (x,t-x))
  simp only [add_sub_cancel_left] at g
  have av := sum_le_sum (s := totals A l u b) (fun t ht =>
    mul_le_mul_of_nonneg_right (perTotal h ht hV)
      (show 0 ≤ tilt h.doubled a t from mul_nonneg (nn _ _) (exp_pos _).le))
  simp only [add_mul,sum_add_distrib,div_mul_eq_mul_div,← sum_div,← mul_sum,g] at av
  rw [h.pairNorm] at e
  rw [entropy,totalMean,div_le_iff₀ z]
  refine av.trans ?_
  change log (volume V) * part A h.doubled (l+l) (u+u) (b+b) a + _ ≤ _
  rw [add_mul,div_mul_eq_mul_div]
  exact add_le_add_right (div_le_div_of_nonneg_right e (by norm_num)) _

omit h in
theorem detCost {V : Sq r} (hV : V.PosDef) :
    log (volume V) + (r:ℝ)/2 = log ((2*π*exp 1) • V).det / 2 := by
  have hd := hV.det_pos
  rw [volume,log_mul (by positivity) (by positivity),log_pow,log_sqrt (by positivity),
    log_sqrt hd.le,det_smul,Fintype.card_fin,log_mul (by positivity) hd.ne',log_pow,
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  ring

end Mass.Bisection
