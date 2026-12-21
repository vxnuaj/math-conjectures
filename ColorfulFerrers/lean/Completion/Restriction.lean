import Completion.SubgridLines

/-! Box restriction with the original subunit masses, including the case
    where all coordinates have been fixed. -/

noncomputable section
open Finset
open scoped Classical
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type} [Fintype I]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (w : Law V) (o : Point V) (s : Finset I) (L : ∀ i, Finset (V i)) (P : Rel V)

theorem drop_fixed (ho : inside L o) (hf : fixed o s L)
    (hp : 0 < Hbox w o univ (retain L P)) :
    0 < factor o s L P w ∧
    0 < Hbox (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) ∧
    minor w o univ (retain L P) / Hbox w o univ (retain L P) =
      minor (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) /
      Hbox (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) := by
  rw [lines_scale o s L P w ho hf] at hp
  have hf' := pos_of_mul_pos_left hp (H_nn _ _ _ _)
  refine ⟨hf',pos_of_mul_pos_right hp hf'.le,?_⟩
  rw [minor_scale o s L P w ho hf,lines_scale o s L P w ho hf,mul_div_mul_left _ _ hf'.ne']

/-- Retain any box containing `o`, dropping any of its fixed coordinates.
    The original default `p` need not belong to the box. -/
theorem box_restriction (ho : inside L o) (hf : fixed o s L) (p : Point V)
    (hp : 0 < Hbox w p univ P) :
    0 < Hbox (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) ∧
    minor w p univ P / Hbox w p univ P ≤
      minor (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) /
      Hbox (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) := by
  obtain ⟨hd,hh⟩ := change_base p w o P
  rw [hh] at hp
  obtain ⟨hpos,hle⟩ := retain_bound o L w hp
  obtain ⟨_,ht,he⟩ := drop_fixed w o s L P ho hf hpos
  rw [hd,hh]
  exact ⟨ht,hle.trans_eq he⟩

/-- Delete exactly the singleton axes. In a binary box the remaining axes
    are precisely the two-label axes. -/
def freeAxes (L : ∀ i, Finset (V i)) : Finset I := univ.filter fun i => 1 < (L i).card

omit [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem fixed_freeAxes (ho : inside L o) : fixed o (freeAxes L) L := by
  intro i hi
  have h : (L i).card ≤ 1 := by simpa [freeAxes] using hi
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (ho i)) (by simpa using h)).symm

theorem restrict_free (ho : inside L o) (p : Point V) (hp : 0 < Hbox w p univ P) :
    let s := freeAxes L
    let u := subLaw s L w
    let q := base o s L ho
    let Q := P ∘ embed o s L
    0 < Hbox u q univ Q ∧ minor w p univ P / Hbox w p univ P ≤
      minor u q univ Q / Hbox u q univ Q :=
  box_restriction w o _ L P ho (fixed_freeAxes o L ho) p hp

end Ferrers.Restriction
