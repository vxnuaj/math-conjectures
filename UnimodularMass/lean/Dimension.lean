import RoundMix
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {p : Vec n → ℝ}
    {l u : Vec n} {B : Finset (Vec n)}

theorem dimLossMono : Monotone dimLoss := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right h 1)) (log_nonneg (by norm_num))

namespace Info

/-- At the last step a projected entropy can be retained directly. Earlier
steps compare the entropy gains of the full law and of its projection. -/
theorem stepEntropy (hp : OnSet B p) {T : Finset ℝ} {w : ℝ → ℝ} {i : Fin n}
    {k : Vec r → ℝ → ℤ} (h : JointCuts B p A.mulVec (coord i) T w k)
    {J : Finset (Fin n)} (d : decodes p A (insert i J)) (no : i ∉ J)
    {v : ℝ → Vec n → ℝ}
    (hv : ∀ t ∈ T, Ruled A B b (branch B p A.mulVec (coord i) k t) (v t))
    (loss : ∀ t ∈ T,
      Hcond A B (branch B p A.mulVec (coord i) k t) - dimLoss J.card ≤ Hfin B (v t)) :
    Hcond A B p - dimLoss (insert i J).card ≤ Hfin B (mix T w v) := by
  have law (t) (ht : t ∈ T) := (hv t ht).law
  have first := branchProjection hp h hv
  rw [card_insert_of_notMem no,branchConditional hp h]
  by_cases empty : J = ∅
  · subst J
    have zero (t) (ht : t ∈ T) :
        w t * Hcond A B (branch B p A.mulVec (coord i) k t) = 0 := by
      rw [determined (branchLaw hp h ht) (branchDecodes d B k t),mul_zero]
    rw [sum_eq_zero zero,zero_add,card_empty,show dimLoss (0+1) = 0 by simp [dimLoss],sub_zero]
    exact first.trans (entSub (mixLaw h.cuts.law law) _)
  have g := gain h.cuts.law law (coord i)
  have bound (t) (ht : t ∈ T) : w t * H B (v t) (coord i) ≤ w t * log 2 :=
    mul_le_mul_of_nonneg_left (nearEntropy (law _ ht)
      ((hv t ht).retains i (branchFixed _ _ _ _ _ _))) (h.cuts.law.nn t)
  have cap := sum_le_sum bound
  rw [← sum_mul,h.cuts.law.norm,one_mul] at cap
  have lb := sum_le_sum (s := T) (fun t ht =>
    mul_le_mul_of_nonneg_left (loss t ht) (h.cuts.law.nn t))
  simp only [mul_sub,sum_sub_distrib] at lb
  rw [← sum_mul,h.cuts.law.norm,one_mul] at lb
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have eq : dimLoss (J.card + 1) = dimLoss J.card + log 2 := by
    rw [dimLoss,dimLoss,add_tsub_cancel_right,Nat.cast_sub pos,Nat.cast_one]; ring
  rw [eq]
  linarith only [first,g,cap,lb]

theorem construct (integral : BoxIntegral A l u b) (J : Finset (Fin n))
    (hp : OnSet (Icc l u) p) (hm : meanOutput A (Icc l u) p b) (d : decodes p A J) :
    ∃ q, Ruled A (Icc l u) b p q ∧ Hcond A (Icc l u) p - dimLoss J.card ≤ Hfin (Icc l u) q := by
  induction J using Finset.induction_on generalizing p with
  | empty =>
    obtain ⟨q,hq,onF,ord,eq,near⟩ := roundedLaw integral hp hm
    refine ⟨q,⟨hq,onF,ord,fun i _ => ?_⟩,?_⟩
    · rw [meanCoord]
      exact ⟨(meanCoord _ q i).trans (congrFun eq i),fun x _ h => near x h i⟩
    rw [determined hp d,card_empty,show dimLoss 0 = 0 by simp [dimLoss],sub_zero]
    exact hfinNonneg hq
  | @insert i J no ih =>
    obtain ⟨T,w,k,h⟩ := jointCuts hp A.mulVec (coord i)
    have each (t : ℝ) (ht : t ∈ T) := ih (p := branch (Icc l u) p A.mulVec (coord i) k t)
      (branchLaw hp h ht) (sameMean hm (branchPush hp h ht)) (branchDecodes d (Icc l u) k t)
    choose! v hv ent using each
    exact ⟨mix T w v,Qbranch hp h hv,stepEntropy hp h d no hv ent⟩
end Info

theorem dimensionEntropy (integral : BoxIntegral A l u b) (hp : OnSet (Icc l u) p)
    (hm : meanOutput A (Icc l u) p b) :
    balanceAt A (Icc l u) b p (dimLoss (centralDim A l u b)) := by
  obtain ⟨J,c,sep⟩ := projection hp hm
  have mem (x) (hx : p x ≠ 0) : x ∈ Icc l u :=
    Classical.byContradiction fun h => hx (hp.off x h)
  have d : Info.decodes p A J :=
    fun x hx y hy e eq => sep y (mem y hy) hy x (mem x hx) e eq
  obtain ⟨q,hq,bnd⟩ := Info.construct integral J hp hm d
  exact ⟨q,hq.law,hq.onFiber,hq.order,le_trans (sub_le_sub_left (dimLossMono c) _) bnd⟩

theorem dimension : DimensionTarget :=
  fun _ _ _ _ _ _ _ h hp hm => dimensionEntropy h hp hm

theorem combinedEntropy (tu : A.IsTotallyUnimodular) (hp : OnSet (Icc l u) p)
    (hm : meanOutput A (Icc l u) p b) :
    balanceAt A (Icc l u) b p (min (rankCost A) (dimLoss (centralDim A l u b))) :=
  combineDimension dimension tu hp hm

theorem dependent : DependentClaim := by
  intro r n A tu l u b p hp hm
  obtain ⟨q,hq,sub,ord,c⟩ := combinedEntropy tu hp hm
  refine ⟨q,hq,sub,ord,le_trans (sub_le_sub_left (min_le_min le_rfl ?_) _) c⟩
  apply mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) _ (log_nonneg (by norm_num)) (by positivity)
  apply log_le_log (by norm_num)
  apply le_sqrt_of_sq_le
  nlinarith [Real.pi_gt_three,Real.exp_one_gt_d9]
end Mass
