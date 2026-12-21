import Completion.Subgrid

/-! Reindex the retained principal minor on the actual smaller product,
    recording the determinant factor for the discarded axes. -/

noncomputable section
open Finset Function Matrix
open scoped Classical
namespace Ferrers.Restriction
variable {I : Type} [DecidableEq I] {V : I → Type}
  (o : Point V) (s : Finset I) (L : ∀ i, Finset (V i)) (P : Rel V)
  [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (w : Law V)

def inclusion (ho : inside L o) :
    ↥(univ.filter (P ∘ embed o s L)) → ↥(univ.filter (retain L P)) :=
  fun v => ⟨embed o s L v.val, mem_filter.mpr ⟨mem_univ _, embed_inside o s L ho _,
    (mem_filter.mp v.property).2⟩⟩

def rows (ho : inside L o) (hf : fixed o s L) :
    ↥(univ.filter (P ∘ embed o s L)) ≃ ↥(univ.filter (retain L P)) :=
  Equiv.ofBijective (inclusion o s L P ho) (by
    constructor
    · intro u v h
      exact Subtype.ext (embed_injective o s L (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨_,hi,hp⟩ := mem_filter.mp hx
      obtain ⟨v,rfl⟩ := embed_onto o s L hf hi
      exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,hp⟩⟩,rfl⟩)

def fixedWeight := ∏ i ∈ sᶜ, (1 - w.p i (o i))

def factor := fixedWeight o s w ^ (univ.filter (retain L P)).card

theorem entry_embed (x y : Point (SubLabel s L)) :
    w.gram univ id (embed o s L x) (embed o s L y) =
      fixedWeight o s w * (subLaw s L w).gram univ id x y := by
  simp only [Law.gram, Matrix.of_apply, id_eq]
  rw [← prod_compl_mul_prod s]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hn := mem_compl.mp hi
    rw [embed_off o s L x hn, embed_off o s L y hn, Law.self_entry]
  · rw [← prod_coe_sort s]
    refine prod_congr rfl fun i _ => ?_
    rw [embed_on,embed_on]
    simp [Law.entry, subLaw]

theorem minor_scale (ho : inside L o) (hf : fixed o s L) :
    minor w o univ (retain L P) = factor o s L P w *
      minor (subLaw s L w) (base o s L ho) univ (P ∘ embed o s L) := by
  let e := rows o s L P ho hf
  let M := cut (w.gram univ id) (univ.filter (retain L P))
  let N := cut ((subLaw s L w).gram univ id) (univ.filter (P ∘ embed o s L))
  have h : M.submatrix e e = fixedWeight o s w • N := by
    ext i j
    exact entry_embed o s L w i.val j.val
  change (cut (w.gram univ id) ((grid o univ).filter (retain L P))).det = _ *
    (cut ((subLaw s L w).gram univ id)
      ((grid (base o s L ho) univ).filter (P ∘ embed o s L))).det
  rw [grid_full,grid_full]
  change M.det = factor o s L P w * N.det
  rw [← det_submatrix_equiv_self e, h, det_smul, Fintype.card_congr e, Fintype.card_coe]
  rfl

end Ferrers.Restriction
