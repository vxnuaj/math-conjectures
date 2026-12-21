/- Pair the incoming and departing unit slots at a single vertex. -/
import Msverify.ExternalInputs.Planar.Color.Basic
import Mathlib.Data.Finset.Max

namespace Msverify.Planar
open Finset Color
variable {S : Type*} {L R : Finset S} {o : S → ℕ}

/-- A matching without alternating endpoints in the local rotation. -/
structure Pairs (L R : Finset S) (o : S → ℕ) (m : S → S) : Prop where
  maps : ∀ a ∈ L, m a ∈ R
  inj : ∀ a ∈ L, ∀ c ∈ L, m a = m c → a = c
  onto : ∀ b ∈ R, ∃ a ∈ L, m a = b
  nested : ∀ a ∈ L, ∀ c ∈ L,
    Between (o a) (o (m a)) (o c) ↔ Between (o a) (o (m a)) (o (m c))

theorem closest (o : S → ℕ) (hL : L.Nonempty) (hR : R.Nonempty) :
    ∃ a ∈ L, ∃ b ∈ R, ∀ c, c ∈ L ∨ c ∈ R → ¬Between (o a) (o b) (o c) := by
  classical
  obtain ⟨⟨a,b⟩,h,hm⟩ := exists_min_image (L ×ˢ R)
    (fun p => (o p.1 - o p.2) + (o p.2 - o p.1)) (hL.product hR)
  obtain ⟨ha,hb⟩ := mem_product.mp h
  refine ⟨a,ha,b,hb,fun c hc hbet => ?_⟩
  unfold Between at hbet
  rcases hc with hc|hc
  · have := hm (c,b) (mem_product.mpr ⟨hc,hb⟩)
    dsimp at this
    omega
  have := hm (a,c) (mem_product.mpr ⟨ha,hc⟩)
  dsimp at this
  omega

theorem pair (h : L.card = R.card)
    (ho : ∀ a ∈ L, ∀ b ∈ R, o a ≠ o b)
    (hl : ∀ a ∈ L, ∀ b ∈ L, o a = o b → a = b)
    (hr : ∀ a ∈ R, ∀ b ∈ R, o a = o b → a = b) :
    ∃ m, Pairs L R o m := by
  classical
  induction L using Finset.strongInductionOn generalizing R with
  | _ L ih =>
    by_cases hL : L.Nonempty
    · obtain ⟨a,ha,b,hb,adj⟩ := closest o hL (card_pos.mp (h ▸ card_pos.mpr hL))
      obtain ⟨m,hm⟩ := ih (L.erase a) (erase_ssubset ha) (R := R.erase b)
        (by rw [card_erase_of_mem ha,card_erase_of_mem hb,h])
        (fun c hc d hd => ho c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
        (fun c hc d hd => hl c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
        (fun c hc d hd => hr c (mem_of_mem_erase hc) d (mem_of_mem_erase hd))
      let M := Function.update m a b
      have map (c) (hc : c ∈ L) : M c ∈ R := by
        by_cases he : c = a
        · simpa [M,he] using hb
        simpa [M,he] using (mem_of_mem_erase (hm.maps _ (mem_erase.mpr ⟨he,hc⟩)))
      have old (c) (hc : c ∈ L) (he : c ≠ a) :
          M c = m c ∧ M c ≠ b := by
        have hn := (mem_erase.mp (hm.maps c (mem_erase.mpr ⟨he,hc⟩))).1
        simp [M,he,hn]
      have ma : M a = b := Function.update_self _ _ _
      refine ⟨M,map,?_,?_,?_⟩
      · intro c hc d hd hcd
        by_cases ec : c = a
        · by_contra ne
          exact (old d hd (by rintro rfl; exact ne ec)).2 (hcd.symm.trans (ec ▸ ma : M c = b))
        by_cases ed : d = a
        · exact ((old c hc ec).2 (hcd.trans (ed ▸ ma : M d = b))).elim
        rw [(old c hc ec).1,(old d hd ed).1] at hcd
        exact hm.inj _ (mem_erase.mpr ⟨ec,hc⟩) _ (mem_erase.mpr ⟨ed,hd⟩) hcd
      · intro d hd
        by_cases ed : d = b
        · exact ⟨a,ha,ma.trans ed.symm⟩
        obtain ⟨c,hc,hcd⟩ := hm.onto d (mem_erase.mpr ⟨ed,hd⟩)
        obtain ⟨ec,hc⟩ := mem_erase.mp hc
        exact ⟨c,hc,(old c hc ec).1.trans hcd⟩
      intro c hc d hd
      by_cases ec : c = a
      · subst c
        rw [ma]
        exact iff_of_false (adj d (.inl hd)) (adj _ (.inr (map d hd)))
      by_cases ed : d = a
      · subst d
        rw [ma]
        have n1 := adj c (.inl hc)
        have n2 := adj (M c) (.inr (map c hc))
        have n3 := ho a ha (M c) (map c hc)
        have n4 := ho c hc b hb
        have n5 := mt (hl c hc a ha) ec
        have n6 := mt (hr _ (map c hc) b hb) (old c hc ec).2
        unfold Between at *
        omega
      rw [(old c hc ec).1,(old d hd ed).1]
      exact hm.nested _ (mem_erase.mpr ⟨ec,hc⟩) _ (mem_erase.mpr ⟨ed,hd⟩)
    rw [not_nonempty_iff_eq_empty.mp hL] at h ⊢
    have := card_eq_zero.mp h.symm
    subst R
    exact ⟨id,by constructor <;> simp⟩

end Msverify.Planar

