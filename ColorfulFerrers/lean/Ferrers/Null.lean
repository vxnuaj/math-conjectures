import Ferrers.Mass
open Finset Matrix Module
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
 [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
 {R : Type} [Fintype R] [DecidableEq R] (b : Basis R ℤ (lattice V)) (p : Law V)

abbrev Side (V : I → Type) (i : I) := (j : {k // k ≠ i}) → V j.val

def pt (i : I) (l : Side V i) (a : V i) : Point V :=
  (Equiv.piSplitAt i V).symm (a,l)

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
@[simp] theorem pt_axis (i : I) (l : Side V i) (a : V i) : pt i l a i = a :=
  congrArg Prod.fst ((Equiv.piSplitAt i V).apply_symm_apply (a,l))

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
@[simp] theorem pt_line (i : I) (l : Side V i) (a : V i) : Law.line i (pt i l a) = l :=
  congrArg Prod.snd ((Equiv.piSplitAt i V).apply_symm_apply (a,l))

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem split_prod (g : ∀ j, V j → ℝ) (i : I) (l : Side V i) (a : V i) :
    (∏ j, g j (pt i l a j)) =
      g i a * ∏ j ∈ univ.erase i, g j (pt i l a j) := by
  rw [← mul_prod_erase _ _ (mem_univ i),pt_axis]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem split_fixed (g : ∀ j, V j → ℝ) (i : I) (l : Side V i) (a b : V i) :
    (∏ j ∈ univ.erase i, g j (pt i l a j)) =
    ∏ j ∈ univ.erase i, g j (pt i l b j) := by
  refine prod_congr rfl fun j hj => ?_
  exact congrArg (g j) (congrFun ((pt_line i l a).trans (pt_line i l b).symm)
    ⟨j,(mem_erase.mp hj).1⟩)

def Balanced (f : Point V → ℝ) :=
  ∀ (i : I) (l : Side V i), ∑ a, Real.sqrt (p.p i a) * f (pt i l a) = 0

variable [∀ i, Nonempty (V i)]

theorem balanced_iff (f : Point V → ℝ) : scaled b p *ᵥ f = 0 ↔ Balanced p f := by
  let U := realify ℝ (inclusion b)
  have inj : Function.Injective U.mulVec := cast_inj ℝ _ (incl_indep b)
  have eq : scaled b p *ᵥ f = 0 ↔ boundary V ℝ *ᵥ (diagonal (amplitude p) *ᵥ f) = 0 := by
    rw [← reassemble b ℝ,← mulVec_mulVec,scaled,← mulVec_mulVec]
    exact ⟨fun h => by rw [h,mulVec_zero], fun h => inj (h.trans (mulVec_zero U).symm)⟩
  rw [eq]
  have coord (i : I) (l : Side V i) :
      (boundary V ℝ *ᵥ diagonal (amplitude p) *ᵥ f) ⟨i,l⟩ = 0 ↔
      ∑ a, Real.sqrt (p.p i a) * f (pt i l a) = 0 := by
    let a0 := Classical.arbitrary (V i)
    let g := fun j a => Real.sqrt (p.p j a)
    let t := ∏ j ∈ univ.erase i, g j (pt i l a0 j)
    have ht : 0 < t := prod_pos fun j _ => Real.sqrt_pos.mpr (p.pos j _)
    rw [mulVec,dotProduct,← (Equiv.piSplitAt i V).symm.sum_comp
      (fun x => boundary V ℝ ⟨i,l⟩ x * (diagonal (amplitude p) *ᵥ f) x),
      Fintype.sum_prod_type]
    change (∑ a, ∑ r : Side V i, boundary V ℝ ⟨i,l⟩ (pt i r a) *
      (diagonal (amplitude p) *ᵥ f) (pt i r a)) = 0 ↔ _
    simp only [boundary,of_apply,Ferrers.col,pt_line,ite_mul,one_mul,zero_mul,
      sum_ite_eq',mem_univ,if_true,mulVec_diagonal]
    conv_rhs => rw [← mul_eq_zero_iff_left ht.ne',mul_sum]
    apply Iff.of_eq
    congr 1
    refine sum_congr rfl fun a _ => ?_
    have he : amplitude p (pt i l a) = g i a * t := by
      exact (split_prod g i l a).trans (congrArg _ (split_fixed g i l a a0))
    rw [he]
    unfold g
    ring
  exact ⟨fun h i l => (coord i l).mp (congrFun h ⟨i,l⟩),
    fun h => funext fun l => (coord l.1 l.2).mpr (h _ _)⟩

omit [∀ i, Nonempty (V i)] in
theorem kernel_cols (h : ∀ i, ∑ a, p.p i a = 1) (x : Point V) :
    Balanced p (p.gram univ id |>.col x) := by
  intro i l
  let g := fun j a => p.entry j a (x j)
  let u := ∏ j ∈ univ.erase i, g j (pt i l (x i) j)
  have e (a : V i) : (p.gram univ id).col x (pt i l a) = g i a * u :=
    (split_prod g i l a).trans (congrArg _ (split_fixed g i l a (x i)))
  simp_rw [e,← mul_assoc,← sum_mul]
  suffices (∑ a, Real.sqrt (p.p i a) * g i a) = 0 by rw [this,zero_mul]
  have e' (a : V i) : Real.sqrt (p.p i a) * g i a =
      (if a = x i then Real.sqrt (p.p i a) else 0) - p.p i a * Real.sqrt (p.p i (x i)) := by
    simp [g,Law.entry,mul_sub,mul_ite,← mul_assoc,← sq,Real.sq_sqrt (p.pos i a).le]
  simp_rw [e']
  simp [sum_sub_distrib, ← sum_mul,h]

omit [∀ i, DecidableEq (V i)] in
theorem cancel_factor (f : Point V → ℝ) (h : Balanced p f)
    (i : I) (g : ∀ j, V j → ℝ) :
    (∑ y : Point V, Real.sqrt (p.p i (y i)) *
      (∏ j ∈ univ.erase i, g j (y j)) * f y) = 0 := by
  rw [← (Equiv.piSplitAt i V).symm.sum_comp
    (fun y : Point V => Real.sqrt (p.p i (y i)) * (∏ j ∈ univ.erase i, g j (y j)) * f y),
    Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun l _ => ?_
  change (∑ a, Real.sqrt (p.p i (pt i l a i)) *
    (∏ j ∈ univ.erase i, g j (pt i l a j)) * f (pt i l a)) = 0
  let a0 := Classical.arbitrary (V i)
  let t := ∏ j ∈ univ.erase i, g j (pt i l a0 j)
  calc
    _ = t * ∑ a, Real.sqrt (p.p i a) * f (pt i l a) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [pt_axis,split_fixed g i l a a0]
      unfold t; ring
    _ = 0 := by rw [h, mul_zero]

theorem kernel_fixes (f : Point V → ℝ) (h : Balanced p f) :
    p.gram univ id *ᵥ f = f := by
  ext x
  let g := fun (s : Finset I) (j : I) (a : V j) =>
    if j ∈ s then p.entry j (x j) a else if x j = a then (1:ℝ) else 0
  have aux (s : Finset I) : (∑ y : Point V, (∏ j, g s j (y j)) * f y) = f x := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_eq_single x]
      · simp [g]
      · intro y _ ne
        obtain ⟨j,hj⟩ := Function.ne_iff.mp (Ne.symm ne)
        rw [prod_eq_zero (mem_univ j) (by simp [g,hj]),zero_mul]
      · simp
    | @insert i s hi ih =>
      have ee (y : Point V) :
          (∏ j, g (insert i s) j (y j)) * f y =
          (∏ j, g s j (y j)) * f y -
          Real.sqrt (p.p i (x i)) * (Real.sqrt (p.p i (y i)) *
            (∏ j ∈ univ.erase i, g s j (y j)) * f y) := by
        have same : (∏ j ∈ univ.erase i, g (insert i s) j (y j)) =
            ∏ j ∈ univ.erase i, g s j (y j) := by
          refine prod_congr rfl fun j hj => ?_
          simp [g,(mem_erase.mp hj).1]
        rw [← mul_prod_erase univ (fun j => g (insert i s) j (y j)) (mem_univ i),
          ← mul_prod_erase univ (fun j => g s j (y j)) (mem_univ i),same]
        simp only [g,Law.entry,hi,mem_insert_self,if_true,if_false]
        ring
      simp_rw [ee]
      rw [sum_sub_distrib,← mul_sum,cancel_factor p f h,ih,mul_zero,sub_zero]
  simpa [g, Law.gram, mulVec,dotProduct] using aux univ

end Ferrers
