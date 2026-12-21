import Covering.TripleCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Fin.Tuple.Basic

/-! Lower bounds for families of 2d-sets meeting all ordered lists of d
pairwise disjoint triples in two points each. -/
open Finset
noncomputable section
namespace Covers.Product.Triangle
variable {W : Type} [DecidableEq W] {T : Finset W} {H : Finset (Finset W)}
    {d n m k l r : ℕ}

def solves (T : Finset W) (H : Finset (Finset W)) (d : ℕ) : Prop :=
  ∀ f : Fin d → Finset W, (∀ i, f i ∈ T.powersetCard 3) →
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) →
      ∃ A ∈ H, ∀ i, (f i ∩ A).card = 2

def lower (n d m : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] {U : Finset V} {F : Finset (Finset V)},
    U.card = n → F ⊆ U.powersetCard (d*2) → solves U F d → m ≤ F.card

theorem start (n : ℕ) : lower n 0 1 := by
  intro V _ U F _ _ ok
  obtain ⟨A,hA,_⟩ := ok Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  exact card_pos.mpr ⟨A,hA⟩

lemma on_triple (ih : lower (n-3) d l) (size : T.card = n)
    (sub : H ⊆ T.powersetCard ((d+1)*2)) (ok : solves T H (d+1))
    (s) (hs : s ∈ T.powersetCard 3) :
    l ≤ (H.filter fun A => s ∈ passes T A).card := by
  let F := H.filter fun A => s ∈ passes T A
  apply le_trans _ (card_image_le (s := F) (f := fun A => A \ s))
  obtain ⟨st,cs⟩ := mem_powersetCard.mp hs
  apply ih (U := T \ s) (by rw [card_sdiff_of_subset st,size,cs])
  · intro a ha
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨ah,hh⟩ := mem_filter.mp hA
    obtain ⟨at',ac⟩ := mem_powersetCard.mp (sub ah)
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ at',?_⟩
    have si := (mem_passes.mp hh).2
    have su := card_sdiff_add_card_inter A s
    rw [inter_comm A] at su
    omega
  intro f hf hd
  let g : Fin (d+1) → Finset W := Fin.cons s f
  have hg (i) : g i ∈ T.powersetCard 3 := by
    cases i using Fin.cases with
    | zero => exact hs
    | succ i =>
      obtain ⟨h,h'⟩ := mem_powersetCard.mp (hf i)
      exact mem_powersetCard.mpr ⟨h.trans sdiff_subset,h'⟩
  have df (i) := disjoint_of_subset_left (mem_powersetCard.mp (hf i)).1 sdiff_disjoint
  have dg (i j) (h : i ≠ j) : Disjoint (g i) (g j) := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [g] at h ⊢
    · exact (df _).symm
    · exact df _
    · exact hd _ _ h
  obtain ⟨A,ah,hA⟩ := ok g hg dg
  refine ⟨A \ s,mem_image_of_mem _ (mem_filter.mpr ⟨ah,mem_passes.mpr
    ⟨⟨st,cs⟩,hA 0⟩⟩),?_⟩
  intro i
  have e : f i ∩ (A \ s) = f i ∩ A := by
    ext x
    have := disjoint_left.mp (df i)
    simp
    grind
  rw [e]
  exact hA i.succ

lemma double {X Y : Type} [DecidableEq X] (P : Y → Finset X)
    (S : Finset X) (F : Finset Y) (a b : ℕ)
    (low : ∀ s ∈ S, a ≤ (F.filter fun A => s ∈ P A).card)
    (high : ∀ A ∈ F, (S ∩ P A).card ≤ b) :
    S.card * a ≤ F.card * b := by
  calc
    _ = ∑ _ ∈ S, a := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ s ∈ S, (F.filter fun A => s ∈ P A).card := sum_le_sum low
    _ = ∑ A ∈ F, (S ∩ P A).card := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [← card_filter]
      congr 1
    _ ≤ ∑ _ ∈ F, b := sum_le_sum high
    _ = _ := sum_const_nat (fun _ _ => rfl)

def degree (n k : ℕ) := k.choose 2 * (n-k)

theorem step (ih : lower (n-3) d l)
    (cost : (n.choose 3) * l > (m-1) * degree n ((d+1)*2)) :
    lower n (d+1) m := by
  intro V _ U F size sub ok
  have h := double (passes U) (U.powersetCard 3) F l (degree n ((d+1)*2))
    (on_triple ih size sub ok) (by
      intro A ha
      obtain ⟨su,c⟩ := mem_powersetCard.mp (sub ha)
      rw [inter_eq_right.mpr (show passes U A ⊆ U.powersetCard 3 from filter_subset ..),
        passes_card su,c,size]
      exact le_rfl)
  rw [card_powersetCard,size] at h
  by_contra! h'
  exact cost.not_ge (h.trans (Nat.mul_le_mul_right _ (by omega)))

theorem pair_step (ih : lower (n-3) d l) (hn : 3 ≤ n) (hl : 0 < l)
    (cross : ∀ j ≤ (d+1)*2, (d+1)*2+(d+1)*2 ≤ n+j → r ≤ joint n ((d+1)*2) j)
    (cost : (n.choose 3 - degree n ((d+1)*2)) * l > (m-2) * (degree n ((d+1)*2)-r)) :
    lower n (d+1) m := by
  intro V _ U F size sub ok
  obtain ⟨s,hs⟩ := powersetCard_nonempty.mpr (show 3 ≤ U.card by omega)
  obtain ⟨B,hB⟩ := card_pos.mp (hl.trans_le (on_triple ih size sub ok s hs))
  have hb := (mem_filter.mp hB).1
  obtain ⟨bu,bc⟩ := mem_powersetCard.mp (sub hb)
  let S := U.powersetCard 3 \ passes U B
  have small (a) : passes U a ⊆ U.powersetCard 3 := filter_subset ..
  have low (a) (ha : a ∈ S) : l ≤ ((F.erase B).filter fun A => a ∈ passes U A).card := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    apply (on_triple ih size sub ok a h1).trans
    apply card_le_card
    intro A hA
    obtain ⟨aF,h⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => h2 (e ▸ h),aF⟩,h⟩
  have high (A) (ha : A ∈ F.erase B) :
      (S ∩ passes U A).card ≤ degree n ((d+1)*2) - r := by
    obtain ⟨au,ac⟩ := mem_powersetCard.mp (sub (mem_erase.mp ha).2)
    have j := joint_count au bu (ac.trans bc.symm)
    have sum := card_union_add_card_inter A B
    have club := card_le_card (union_subset au bu)
    have cu := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
    rw [size,ac] at j
    have z := (cross (A ∩ B).card (by omega) (by omega)).trans j
    have e : S ∩ passes U A = passes U A \ passes U B := by
      ext x
      have : x ∈ passes U A → x ∈ U.powersetCard 3 := fun h => small _ h
      simp [S]
      grind
    rw [e]
    have a := card_sdiff_add_card_inter (passes U A) (passes U B)
    rw [passes_card au,size,ac] at a
    unfold degree
    omega
  have h := double (passes U) S (F.erase B) _ _ low high
  unfold S at h
  rw [card_sdiff_of_subset (small _),card_powersetCard,passes_card bu,size,bc,card_erase_of_mem hb] at h
  by_contra! h'
  exact cost.not_ge (h.trans (Nat.mul_le_mul_right _ (by omega)))

end Covers.Product.Triangle
