import Covering.FlatEquality

/-! All optimal one-hit covers, and the resulting maximal intersecting family. -/
open Finset
noncomputable section
namespace Polar

variable {d : ℕ}
lemma Flat.axis_aligned {A : Finset (V (d+1))} (ha : Flat A)
    (hh : ∀ x ∈ A, x + axis d ∈ A) : A = Polar.lift (proj A 0) := by
  have hs : A ⊆ Polar.lift (proj A 0) := by
    intro x hx
    have he := point.mp (ha.singular (hh x hx))
    rw [axis_q,point.mp (ha.singular hx),add_zero] at he
    exact mem_lift.mpr ⟨he,mem_image_of_mem _ (mem_slice.mpr ⟨hx,he⟩)⟩
  exact eq_of_subset_of_card_le hs (by rw [lift_card,ha.reduce.card,ha.card,pow_succ'])

theorem meet {A C : Finset (V d)} (ha : Flat A) (hc : Flat C) :
    1 ≤ (A ∩ C).card := by
  induction d with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by simp [ha.card])
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < C.card by simp [hc.card])
    exact hit_one.mpr ⟨x,hx,Subsingleton.elim y x ▸ hy⟩
  | succ d ih =>
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp
      (show 1 < A.card by rw [ha.card]; exact Nat.one_lt_pow (by omega) (by decide))
    have hn : x+y ≠ 0 := fun h => hne (add_right_cancel (h.trans (twice y).symm))
    obtain ⟨f,hf,_,he,ht,_⟩ := carry hn (axis_ne d)
    have htA := ht _ ha
    have htC := ht _ hc
    have eq : A.image f = Polar.lift (proj (A.image f) 0) := by
      apply htA.axis_aligned
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      rw [← he]
      exact mem_image_of_mem _ (by rw [← add_assoc]; exact ha.close w hw x hx y hy)
    have h := ih htA.reduce htC.reduce
    rw [← proj_lift] at h
    rw [← card_image_of_injective (A ∩ C) hf.injective,image_inter _ _ hf.injective,eq]
    exact h.trans (proj_card _)

theorem extremal {S : Finset (V d)} :
    Cover S 1 ∧ S.card ≤ 2^d ↔ Flat S := by
  constructor
  · exact fun ⟨hs,hc⟩ => rigidity hs (le_antisymm hc (one_lower hs))
  exact fun h => ⟨⟨h.singular,fun _ h' => meet h h'⟩,h.card.le⟩

theorem maximal {S : Finset (V d)} (hs : S ⊆ points d) (hc : S.card = 2^d)
    (hn : ¬Flat S) : ∃ A : Finset (V d), Flat A ∧ Disjoint S A := by
  by_contra! h
  refine hn (extremal.mp ⟨⟨hs,fun A ha => ?_⟩,hc.le⟩)
  have hh := not_disjoint_iff.mp (h A ha)
  exact hit_one.mpr hh

end Polar
