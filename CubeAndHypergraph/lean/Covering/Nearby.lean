import Covering.RareSample

/-! A point of a row has at most a squared linear number of possible
predecessors under changes at two free positions. -/
noncomputable section
open Finset Classical
namespace Cube.Rare
variable {I : Type} [DecidableEq I] {q r : ℕ}
    {D J : Finset I} {P Q : Cell I q} {S : Finset (Cell I q)}

def step (D : Finset I) (S : Finset (Cell I q)) :=
  S ∪ (D ×ˢ (univ : Finset (Option (Fin q)))).biUnion fun p =>
    S.image (fun P => Function.update P p.1 p.2)

def factor (q d : ℕ) := 1+d*(q+1)

lemma step_bound (D : Finset I) (S : Finset (Cell I q)) :
    (step D S).card ≤ factor q D.card*S.card := by
  apply (card_union_le ..).trans
  rw [factor,add_mul,one_mul]
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ => S.card) (fun _ _ => card_image_le)).trans
  rw [sum_const,smul_eq_mul,card_product,card_univ,Fintype.card_option,Fintype.card_fin]

lemma steps_bound (D : Finset I) (S : Finset (Cell I q)) (r : ℕ) :
    ((step D)^[r] S).card ≤ factor q D.card^r*S.card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (step_bound ..).trans (Nat.mul_le_mul_left _ ih)

lemma near (hq : Q ∈ S) (hJ : J ⊆ D) (hc : J.card ≤ r)
    (he : ∀ i, i ∉ J → P i = Q i) :
    P ∈ (step D)^[r] S := by
  induction r generalizing P J with
  | zero =>
    have hx := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have hp : P = Q := funext fun i => he i (by simp [hx])
    simpa [hp]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases eq_empty_or_nonempty J with h0|⟨i,hi⟩
    · exact mem_union_left _ (ih hJ (by simp [h0]) he)
    let W := Function.update P i (Q i)
    have hw : W ∈ (step D)^[r] S := by
      apply ih ((erase_subset i J).trans hJ)
      · rw [card_erase_of_mem hi]; omega
      intro j hj
      by_cases hji : j = i
      · simp [W,hji]
      simp [W,hji,he j (fun h => hj (mem_erase.mpr ⟨hji,h⟩))]
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨(i,P i),mem_product.mpr ⟨hJ hi,mem_univ _⟩,mem_image.mpr ⟨W,hw,?_⟩⟩)
    funext j
    by_cases hji : j=i <;> simp [W,hji]

end Cube.Rare
