import Completion.Maximum
import Signed.Probability

/-! Positive line product, degenerate alphabets and the rank of the
complete oriented boundary. -/
noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Article
open Signed
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]

/-- A positive line product is exactly the absence of an uncompleted ridge. -/
theorem H_positive (p : Law V) (S : Rel V) :
    0 < H p S ↔ ∀ r : Ridge V, ∃ x, ¬ S x ∧ ridgeSet r ⊆ Signed.face univ x := by
  unfold H ridgeProduct
  constructor
  · intro hp r
    by_contra! hn
    apply hp.ne'
    apply prod_eq_zero (mem_univ r)
    refine sum_eq_zero fun x hx => if_neg (hn x ?_)
    exact (mem_filter.mp hx).2
  intro h
  refine prod_pos fun r _ => sum_pos' (fun x _ => ?_) ?_
  · split
    · exact (p.pos _ _).le
    exact le_rfl
  obtain ⟨x,hx,ha⟩ := h r
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩, by rw [if_pos ha]; exact p.pos _ _⟩

theorem singleton_zero (p : Law V) (S : Rel V) (i : I) (hi : Fintype.card (V i) = 1)
    (x : Point V) (hx : S x) : H p S = 0 := by
  haveI : Subsingleton (V i) := Fintype.card_le_one_iff_subsingleton.mp hi.le
  unfold H ridgeProduct
  apply prod_eq_zero (mem_univ (lineRidge i x))
  refine sum_eq_zero fun y hy => if_neg ?_
  intro h
  have k : Law.line i y = Law.line i x := (ridge_contains_iff _ _).mp h
  have eq : y = x := (Equiv.piSplitAt i V).injective (Prod.ext (Subsingleton.elim _ _) k)
  exact (mem_filter.mp hy).2 (eq.symm ▸ hx)

theorem line_forms (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (o : Point V) (S : Rel V) :
    H (normal w hw) S = Hbox (normal w hw) o univ S := by
  rw [Hbox_eq,H_eq _ o]

variable [Nontrivial I] (e : I ≃ Fin (Fintype.card I))

theorem oriented_rank :
    Module.finrank ℚ (LinearMap.range (differential e ℚ (univ : Finset (Point V))
      (Fintype.card I))) =
    Fintype.card (Point V) - ∏ i, (Fintype.card (V i) - 1) := by
  rw [← (toUnsigned e ℚ (univ : Finset (Point V))).finrank_map_eq,top_range,
    coe_univ,Set.image_univ]
  exact Enumeration.boundary_rank (Classical.arbitrary (Point V))

theorem tree_card (T : Finset (Point V)) (h : SpanningTree e T) :
    T.card = Fintype.card (Point V) - ∏ i, (Fintype.card (V i) - 1) := by
  let b := Module.Free.chooseBasis ℤ (lattice V)
  rw [size_tree b ((Signed.tree_iff _ _).mp h),← full_rank b]
  exact Enumeration.boundary_rank (Classical.arbitrary (Point V))

end Ferrers.Article
