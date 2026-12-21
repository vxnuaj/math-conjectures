import Ferrers.Comparison
open Finset
noncomputable section
namespace Ferrers

theorem tail_count {X : Type} [LinearOrder X] (S : Finset X) (k : ℕ) :
    #{x ∈ S | #{y ∈ S | x ≤ y} ≤ k} ≤ k := by
  let T := S.filter fun x => (S.filter fun y => x ≤ y).card ≤ k
  rcases T.eq_empty_or_nonempty with h|h
  · change T.card ≤ k
    simp [h]
  have m := (mem_filter.mp (T.min'_mem h)).2
  exact le_trans (card_le_card (fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,T.min'_le x hx⟩)) m

theorem head_count {X : Type} [LinearOrder X] (S : Finset X) (k : ℕ) :
    #{x ∈ S | #{y ∈ S | y ≤ x} ≤ k} ≤ k := by
  let T := S.filter fun x => (S.filter fun y => y ≤ x).card ≤ k
  rcases T.eq_empty_or_nonempty with h|h
  · change T.card ≤ k
    simp [h]
  have m := (mem_filter.mp (T.max'_mem h)).2
  exact le_trans (card_le_card (fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,T.le_max' x hx⟩)) m

variable {m : ℕ} (C : Finset (Fin m))
def wrongOnes := C.filter fun i => i.val < Cᶜ.card
def wrongZeros := Cᶜ.filter fun j => Cᶜ.card ≤ j.val
def early (i : Fin m) := Cᶜ.filter fun l => l.val < Cᶜ.card ∧ i < l ∧
  l.val ≤ i.val + 2 * (wrongOnes C).card
def late (j : Fin m) := C.filter fun l => Cᶜ.card ≤ l.val ∧ l < j ∧
  j.val ≤ l.val + 2 * (wrongOnes C).card

theorem wrong_eq : (wrongOnes C).card = (wrongZeros C).card := by
  let z := Cᶜ.card
  let T := univ.filter fun i : Fin m => i.val < z
  have h : T.image Fin.val = range z := by
    ext k
    simp only [T,mem_image,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩;exact hi
    · intro hk
      have b : z ≤ m := by simpa using card_le_univ Cᶜ
      exact ⟨⟨k,hk.trans_le b⟩,hk,rfl⟩
  have e := congrArg Finset.card h
  rw [card_image_of_injective _ Fin.val_injective,card_range] at e
  have h1 : T = wrongOnes C ∪ (Cᶜ.filter fun i => i.val < z) := by
    ext i; simp [T,wrongOnes,z];tauto
  have h2 : Disjoint (wrongOnes C) (Cᶜ.filter fun i => i.val < z) := by
    exact disjoint_left.mpr fun _ a b => (mem_compl.mp (mem_filter.mp b).1) (mem_filter.mp a).1
  rw [h1,card_union_of_disjoint h2] at e
  have h3 := card_filter_add_card_filter_not (s := Cᶜ) (fun i => i.val < z)
  simp only [not_lt] at h3
  change _ + (wrongZeros C).card = z at h3
  omega

theorem short_alternative {i j : Fin m} (hi : i ∈ wrongOnes C) (hj : j ∈ wrongZeros C) :
    j.val ≤ i.val + 2 * (wrongOnes C).card ∨
    #{l ∈ wrongZeros C | j ≤ l} ≤ (early C i).card ∨
    #{l ∈ wrongOnes C | l ≤ i} ≤ (late C j).card := by
  let A := wrongOnes C
  let B := wrongZeros C
  let z := Cᶜ.card
  let k := A.card
  have iz : i.val < z := (mem_filter.mp hi).2
  have zj : z ≤ j.val := (mem_filter.mp hj).2
  have eq : B.card = k := (wrong_eq C).symm
  have u : Ico (i.val+1) (min z (i.val+2*k+1)) ⊆
      ((A.filter fun l => i < l) ∪ early C i).image Fin.val := by
    intro a ha
    simp only [mem_Ico,lt_min_iff] at ha
    let l : Fin m := ⟨a,ha.2.1.trans_le zj |>.trans j.isLt⟩
    refine mem_image.mpr ⟨l,mem_union.mpr ?_,rfl⟩
    by_cases h : l ∈ C
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨h,ha.2.1⟩,ha.1⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_compl.mpr h,ha.2.1,ha.1,Nat.le_of_lt_succ ha.2.2⟩)
  have v : Ico (max z (j.val-2*k)) j.val ⊆
      ((B.filter fun l => l < j) ∪ late C j).image Fin.val := by
    intro a ha
    simp only [mem_Ico,max_le_iff] at ha
    let l : Fin m := ⟨a,ha.2.trans j.isLt⟩
    refine mem_image.mpr ⟨l,mem_union.mpr ?_,rfl⟩
    by_cases h : l ∈ C
    · exact Or.inr (mem_filter.mpr ⟨h,ha.1.1,ha.2,Nat.sub_le_iff_le_add.mp ha.1.2⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_compl.mpr h,ha.1.1⟩,ha.2⟩)
  have bu := (card_le_card u).trans (card_image_le.trans (card_union_le _ _))
  have bv := (card_le_card v).trans (card_image_le.trans (card_union_le _ _))
  rw [Nat.card_Ico] at bu bv
  have e1 := card_filter_add_card_filter_not (s := A) (fun l => l ≤ i)
  have e2 := card_filter_add_card_filter_not (s := B) (fun l => j ≤ l)
  simp only [not_le] at e1 e2
  change _ + _ = k at e1
  change j.val ≤ i.val + 2*k ∨ #{l ∈ B | j ≤ l} ≤ _ ∨ #{l ∈ A | l ≤ i} ≤ _
  omega

def closeInv := (univ : Finset (Fin m × Fin m)).filter fun p =>
  p.1 ∈ C ∧ p.2 ∉ C ∧ p.1 < p.2 ∧ p.2.val ≤ p.1.val + 2 * (wrongOnes C).card

theorem short_count : (wrongOnes C).card ^ 2 ≤ (closeInv C).card := by
  let A := wrongOnes C
  let B := wrongZeros C
  let D := A ×ˢ B
  let K := D.filter fun p => p.2.val ≤ p.1.val + 2*A.card
  let E := D.filter fun p => #{l ∈ B | p.2 ≤ l} ≤ (early C p.1).card
  let F := D.filter fun p => #{l ∈ A | l ≤ p.1} ≤ (late C p.2).card
  let U := (univ : Finset (Fin m × Fin m)).filter fun p => p.1 ∈ A ∧ p.2 ∈ early C p.1
  let V := (univ : Finset (Fin m × Fin m)).filter fun p => p.2 ∈ B ∧ p.1 ∈ late C p.2
  have cov : D ⊆ K ∪ E ∪ F := by
    intro p h
    have he := mem_product.mp h
    rcases short_alternative C he.1 he.2 with l|l|l
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,l⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,l⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨h,l⟩)
  have eu : E.card ≤ U.card := by
    unfold E U D
    rw [card_filter,card_filter,sum_product,Fintype.sum_prod_type]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i hi
    simp only [hi,true_and,← card_filter,filter_mem_eq_inter,univ_inter]
    exact tail_count B (early C i).card
  have fv : F.card ≤ V.card := by
    unfold F V D
    rw [card_filter,card_filter,sum_product_right,Fintype.sum_prod_type,sum_comm (s := univ)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro i hi
    simp only [hi,true_and,← card_filter,filter_mem_eq_inter,univ_inter]
    exact head_count A (late C i).card
  have dis : Disjoint K U := by
    intro R hr hs p hp
    have h := (mem_filter.mp (hr hp)).1
    exact (not_lt_of_ge (mem_filter.mp (mem_product.mp h).2).2
      (mem_filter.mp (mem_filter.mp (hs hp)).2.2).2.1).elim
  have dis' : Disjoint (K ∪ U) V := by
    rw [disjoint_left]
    intro p h h'
    have a : p.1 ∈ A := (mem_union.mp h).elim
      (fun m => (mem_product.mp (mem_filter.mp m).1).1) (fun m => (mem_filter.mp m).2.1)
    exact not_lt_of_ge (mem_filter.mp (mem_filter.mp h').2.2).2.1 (mem_filter.mp a).2
  have sub : K ∪ U ∪ V ⊆ closeInv C := by
    intro p h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨d,e⟩ := mem_filter.mp h
        obtain ⟨a,b⟩ := mem_product.mp d
        exact ⟨(mem_filter.mp a).1,mem_compl.mp (mem_filter.mp b).1,
          Fin.lt_def.mpr (lt_of_lt_of_le (mem_filter.mp a).2 (mem_filter.mp b).2),e⟩
      · obtain ⟨a,b⟩ := (mem_filter.mp h).2
        exact ⟨(mem_filter.mp a).1,mem_compl.mp (mem_filter.mp b).1,(mem_filter.mp b).2.2⟩
    · obtain ⟨b,a⟩ := (mem_filter.mp h).2
      exact ⟨(mem_filter.mp a).1,mem_compl.mp (mem_filter.mp b).1,(mem_filter.mp a).2.2⟩
  have lo := (card_le_card cov).trans (card_union_le _ _)
  have hi := card_le_card sub
  rw [card_union_of_disjoint dis',card_union_of_disjoint dis] at hi
  have eq : D.card = (wrongOnes C).card ^ 2 := by
    rw [show D = A ×ˢ B from rfl,card_product,show B.card = A.card from (wrong_eq C).symm,sq]
  rw [← eq]
  exact lo.trans ((add_le_add ((card_union_le K E).trans (Nat.add_le_add_left eu _)) fv).trans hi)
end Ferrers
