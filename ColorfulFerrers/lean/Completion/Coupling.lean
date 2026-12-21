import Completion.BoundaryCases

/-! The finite obstruction to an inclusion coupling in the introduction. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article.Square
open Signed Stab
abbrev V : Bool → Type := fun _ => Bool
abbrev Sample := (r : Ridge V) → Signed.Completion r

def covered (g : Sample) := univ.image (fun r => (g r).val)

/-- Complete a line with the label of the other coordinate, except that in
the cyclic rule the second coordinate is completed with the opposite label. -/
def rule (cyclic : Bool) : Sample := fun r =>
  let b := r.2 ⟨!r.1,by simp⟩
  let a := if cyclic && r.1 then !b else b
  ⟨pt r.1 r.2 a,(ridge_contains_iff _ _).mpr (pt_line _ _ _)⟩

theorem on_line (cyclic i : Bool) (x : Point V)
    (h : x i = if cyclic && i then !x (!i) else x (!i)) : x ∈ covered (rule cyclic) := by
  refine mem_image.mpr ⟨lineRidge i x,mem_univ _,?_⟩
  apply (Equiv.piSplitAt i V).injective
  change (Equiv.piSplitAt i V) ((Equiv.piSplitAt i V).symm
    ((if cyclic && i then !x (!i) else x (!i)),Law.line i x)) = _
  rw [Equiv.apply_symm_apply]
  exact Prod.ext h.symm rfl

theorem cyclic_result : covered (rule true) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : x false = x true
  · exact on_line true false x h
  apply on_line true true
  change x true = !x false
  change (x false : Bool) ≠ x true at h
  exact (Bool.eq_not_of_ne (Ne.symm h))

theorem matching_result :
    covered (rule false) = ({fun _ => false,fun _ => true} : Finset (Point V)) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    let b := r.2 ⟨!r.1,by simp⟩
    have eq : (rule false r).val = fun _ => b := by
      funext i
      change pt (V := V) r.1 r.2 b i = b
      by_cases hi : i = r.1
      · rw [hi,pt_axis]
      have he : i = !r.1 := Bool.eq_not_of_ne hi
      exact (congrFun (pt_line (V := V) r.1 r.2 b) ⟨i,hi⟩).trans
        (congrArg r.2 (Subtype.ext he))
    rw [eq]
    cases hb : b <;> simp
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact on_line false false _ rfl

theorem cyclic_card : (covered (rule true)).card = 4 := by
  rw [cyclic_result,card_univ]
  simp [Point,V,Fintype.card_pi]

theorem matching_card : (covered (rule false)).card = 2 := by
  rw [matching_result,card_pair]
  exact fun h => Bool.false_ne_true (congrFun h false)

variable (e : Bool ≃ Fin (Fintype.card Bool)) (w : ∀ i, V i → ℝ)
    (hw : ∀ i a, 0 < w i a)

theorem three (T : TreeSample e V) : T.val.card = 3 := by
  rw [tree_card e T.val T.property]
  simp [Point,V,Fintype.card_pi]

theorem positive_choice (g : Sample) : 0 < (choices w hw).p g := by
  change 0 < ∏ r : Ridge V, (normal w hw).p r.1 ((g r).val r.1)
  exact prod_pos fun r _ => (normal w hw).pos _ _

/-- Even an arbitrary distribution on the trees cannot give inclusion in
either direction almost surely, provided the second marginal is prescribed. -/
theorem no_inclusion (J : Stab.Dist (TreeSample e V × Sample))
    (h : ∀ g, ∑ T, J.p (T,g) = (choices w hw).p g) :
    0 < J.mass (fun z => ¬ z.1.val ⊆ covered z.2) ∧
    0 < J.mass (fun z => ¬ covered z.2 ⊆ z.1.val) := by
  have witness (q : TreeSample e V × Sample → Prop) (g : Sample)
      (a : ∀ T, q (T,g)) : 0 < J.mass q := by
    have ex : ∃ T, 0 < J.p (T,g) := by
      by_contra! he
      exact (not_lt.mpr (sum_nonpos (fun T _ => he T))) ((h g).trans_gt (positive_choice w hw g))
    obtain ⟨T,hT⟩ := ex
    simp only [Stab.Dist.mass,Stab.Dist.avg]
    exact sum_pos' (fun z _ => mul_nonneg (J.nn z) (by split <;> norm_num))
      ⟨(T,g),mem_univ _,by rw [if_pos (a T),mul_one]; exact hT⟩
  constructor
  · refine witness _ (rule false) fun T hsub => ?_
    have k : T.val.card ≤ (covered (rule false)).card := card_le_card hsub
    rw [three,matching_card] at k
    omega
  refine witness _ (rule true) fun T hsub => ?_
  have k : (covered (rule true)).card ≤ T.val.card := card_le_card hsub
  rw [cyclic_card,three] at k
  omega

end Ferrers.Article.Square
