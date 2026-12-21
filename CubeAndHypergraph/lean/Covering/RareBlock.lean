import Covering.RareCoupled

/-! The two tests and the terminal all-active repair within a
single interval of bottom sizes. -/
open Finset Classical
noncomputable section
namespace Cube.Rare
open Focus
variable {I : Type} [DecidableEq I] [Fintype I]
    {q d a b l L k e z t : ℕ} [NeZero q] {g : Bool} {M M' u p p' : ℝ}

def supply (I : Type) [Fintype I] [DecidableEq I] (q d a b l t : ℕ) [NeZero q]
    (g : Bool) (M M' : ℝ) :=
  ∀ (D : Finset I) (x : I → Fin q), D.card=d →
    t ≤ (anchors a g D x l).card ∧
    t ≤ ((Idle.hits g D x l).filter fun P => D ⊆ live (plain a P)).card ∧
    M+(factor q d:ℝ)^2*M' ≤ (central a b g D x l).card

def shortDim (b l z : ℕ) := b+2+l+z

lemma budget {X Y Z U T s s' : ℝ}
    (hx : X ≤ p*T+1/2^e*U) (hy : Y ≤ p'*s+1/2^e*U)
    (hz : Z+p'*s ≤ 1/2^e*U+p'*(1/2^z*s')) :
    X+(Y+Z) ≤ p*T+p'/2^z*s'+3/2^e*U := by
  simp only [div_eq_mul_inv] at *
  linarith only [hx,hy,hz]

theorem block (k : ℕ) (ha : a < q) (ha' : 2 ≤ a) (hb : g = true → b=0)
    (ht : 0 < t) (hc : supply I q d a b l t g M M')
    (hp : funded q d L (shortDim b l z) e t M u p)
    (hp' : funded q d L (shortDim b l z + (d+e)) e t M' u p') :
    ∃ S ⊆ band I q l a d L k,
      (S.card:ℝ) ≤ p*(band I q l a b L k).card +
        p'/2^z*(band I q l a (b+2) L k).card +
        3/2^e*(band I q l a d L k).card ∧
      ∀ D : Finset I, D.card=d → ∀ x : I → Fin q, (fixedSet a D x).card ≤ k →
        k < (fixedSet a D x).card+L → t ≤ (S ∩ Idle.hits g D x l).card := by
  let S := band I q l a d L k
  let T := band I q l a (b+2) L k
  let s := shortDim b l z
  obtain ⟨w,hw⟩ := coupled a S T hp'.1 (r:=k+s) (a:=d+e) (e:=e) (z:=z)
    (fun P h => by have hh := size_bound h; unfold s shortDim; omega)
    (fun P h => by have hh := size_bound h; unfold s shortDim; omega)
  have hv : Fintype.card (Bits (k+s) × Bits (d+e)) = 2^(k+(s+(d+e))) := by
    rw [Fintype.card_prod,bits_card,bits_card,← pow_add,add_assoc]
  obtain ⟨A,hA,h1,ta⟩ := sample (short w) (fun _ => True) a b l g (k:=k) (bits_card _) hp
  obtain ⟨B,hB,h2,tb⟩ := sample w exception a (b+2) l g (k:=k) hv hp'
  let C := S.filter fun P => ¬Indep w (live (plain a P))
  refine ⟨A ∪ (B ∪ C),union_subset hA (union_subset hB (filter_subset ..)),?_,?_⟩
  · have h3 : ((A ∪ (B ∪ C)).card:ℝ) ≤ A.card + ((B.card:ℝ)+C.card) := by
      exact_mod_cast (card_union_le A (B ∪ C)).trans
        (Nat.add_le_add_left (card_union_le B C) _)
    have h4 : ((T.filter fun P => exception (label w (plain a P))).card:ℝ) ≤
        countDep a (short w) T := by
      apply Nat.cast_le.mpr
      apply card_le_card
      exact fun _ h => mem_filter.mpr
        ⟨(mem_filter.mp h).1,exception_bad (mem_filter.mp h).2⟩
    have h5 : (B.card:ℝ) ≤ p'*countDep a (short w) T + 1/2^e*S.card :=
      h2.trans (add_le_add (mul_le_mul_of_nonneg_left h4 hp'.1) le_rfl)
    simp only [filter_true] at h1
    exact h3.trans (budget h1 h5 hw)
  intro D hd x hk hu
  obtain ⟨hanc,hfull,hm⟩ := hc D x hd
  by_cases hi : Indep w (fixedSet a D x ∪ D)
  · have hM : 0 < M := (Nat.cast_pos.mpr ht).trans_le hp.2.2.1
    rw [← hd] at hm
    rcases either_sample ha ha' hb hi hM hm with ⟨hv',he⟩|he
    · exact (ta D x hd hk hu hanc hv' he).trans (card_le_card
        (inter_subset_inter subset_union_left Subset.rfl))
    exact (tb D x hd hk hu hanc (hi.mono subset_union_left) he).trans (card_le_card
      (inter_subset_inter (Subset.trans subset_union_left subset_union_right) Subset.rfl))
  apply hfull.trans
  apply card_le_card
  intro P hp
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  have hrow := Idle.hits_row _ _ _ _ hs
  refine mem_inter.mpr ⟨mem_union_right _ (mem_union_right _ (mem_filter.mpr
    ⟨row_band hd hk hu hrow,?_⟩)),hs⟩
  intro h
  apply hi
  apply h.mono
  rw [live_eq a hrow,inter_eq_left.mpr hl]

end Cube.Rare
